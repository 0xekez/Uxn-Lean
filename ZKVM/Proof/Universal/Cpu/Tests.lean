import ZKVM.Proof.Universal.Cpu.Shapes

/-! Tests for conditional jumps and closed-host port selection. One
zero test for each of the three possible condition bytes and for each
of the six distinguished ports at both access widths. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Tests
open Air Host Polynomial Proximity
variable {R : Type} {d : Nat}

abbrev Key := Fin 3 ⊕ Bool × Fin 6

def index : Key ≃ Fin 15 :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr finTwoEquiv.symm
    (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

def port : Fin 6 → Byte
  | 0 => Port.Console.vectorLow
  | 1 => Port.Console.write
  | 2 => Port.Console.error
  | 3 => Port.File.nameLow
  | 4 => Port.File.lengthLow
  | 5 => Port.File.readLow

def target : Key → Byte
  | .inl _ => 0
  | .inr (s,i) => if s then port i - 1 else port i

def slot : Key → Nat
  | .inl i => 1+i.val
  | .inr _ => 1

abbrev Columns (R : Type) := Key → Lane R 8
abbrev Bytes (R : Type) := Nat → Lane R 8

def honest (R : Type) [Zero R] [One R] (b : Window) : Columns R :=
  fun k => ZeroTest.honest R (b (slot k) ^^^ target k)

def read (w : Columns R) (k : Key) := w k 7

def lift (R : Type) [Zero R] [One R] (b : Window) : Bytes R := fun i => bits R (b i)

def all : List Key := List.ofFn index.symm

def residuals [CommRing R] (b : Bytes R) (w : Columns R) : List R :=
  all.flatMap fun k =>
    ZeroTest.residuals (fun i => b (slot k) i + bits R (target k) i) (w k)

theorem mem (k : Key) : k ∈ all := List.mem_ofFn.mpr ⟨index k,index.symm_apply_apply _⟩

theorem correct (f : Binary) (b : Window) (w : Columns f.K) :
    Vanish (residuals (lift f.K b) w) ↔ w = honest f.K b := by
  have ok (k : Key) :
      Vanish (ZeroTest.residuals (fun i => lift f.K b (slot k) i + bits f.K (target k) i) (w k)) ↔
      w k = honest f.K b k := by
    simp only [lift,← bits_xor f,ZeroTest.correct,honest]
  constructor
  · intro h
    funext k
    exact (ok k).mp fun x hx => h _ (List.mem_flatMap.mpr ⟨k,mem k,hx⟩)
  · intro e x hx
    obtain ⟨k,_,m⟩ := List.mem_flatMap.mp hx
    exact (ok k).mpr (congrFun e k) _ m

theorem read_honest [CommRing R] (b : Window) (k : Key) :
    read (honest R b) k = if b (slot k) = target k then 1 else 0 := by
  have h := ZeroTest.result (n := 7) (b (slot k) ^^^ target k) _
    ((ZeroTest.correct (R := R) _ _).mpr rfl)
  simpa [read,honest,liftBit,BitVec.xor_eq_zero_iff,show Fin.last 7 = (7 : Fin 8) from rfl] using h

def effective (b : Window) (s : Bool) := if s then b 1 + 1 else b 1

theorem read_port [CommRing R] (b : Window) (s : Bool) (i : Fin 6) :
    read (honest R b) (.inr (s,i)) = if effective b s = port i then 1 else 0 := by
  rw [read_honest]
  cases s
  · rfl
  · simp only [slot,target,effective,if_true]
    have e : b 1 = port i - 1 ↔ b 1 + 1 = port i := BitVec.eq_sub_iff_add_eq
    simp only [e]

def deviceReq [CommRing R] (w : Columns R) (s : Bool) : Device → List R
  | .vector => [read w (.inr (s,0)) - 1]
  | .stdout => [read w (.inr (s,1)) - 1]
  | .stderr => [read w (.inr (s,2)) - 1]
  | .name => [read w (.inr (s,3)) - 1]
  | .length => [read w (.inr (s,4)) - 1]
  | .read => [read w (.inr (s,5)) - 1]
  | .plain => [read w (.inr (s,0)),read w (.inr (s,1)),read w (.inr (s,2)),
    read w (.inr (s,3)),read w (.inr (s,4)),read w (.inr (s,5))]

theorem device_ok [Field R] (b : Window) (s : Bool) (d : Device) :
    Vanish (deviceReq (honest R b) s d) ↔ d = device (effective b s) := by
  have on (x y : Byte) : ((if x = y then (1:R) else 0) = 1) ↔ x = y := by split <;> simp_all
  have off (x y : Byte) : ((if x = y then (1:R) else 0) = 0) ↔ x ≠ y := by split <;> simp_all
  cases d <;> simp only [deviceReq,read_port,Vanish,List.forall_mem_cons,
    sub_eq_zero,on,off]
  all_goals
    generalize effective b s = x
    generalize e : device x = d
    unfold device at e
    split at e <;> subst d <;> simp [port] <;> first
      | decide
      | assumption
      | exact ⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩

def map {S : Type} (g : R → S) (w : Columns R) : Columns S := fun i => g ∘ w i

theorem degree [CommRing R] {b : Bytes R[X]} {w : Columns R[X]}
    (hb : ∀ i, Bounded d (b i)) (hw : ∀ i, Bounded d (w i)) :
    Quadratic d (residuals b w) := by
  intro x hx
  obtain ⟨k,_,m⟩ := List.mem_flatMap.mp hx
  refine ZeroTest.degree (fun i => degree_add (hb _ i) ?_) (hw k) _ m
  unfold bits liftBit
  split <;> simp

theorem eval_residuals [CommRing R] (t : R) (b : Bytes R[X]) (w : Columns R[X]) :
    (residuals b w).map (eval t) =
      residuals (fun i => eval t ∘ b i) (map (eval t) w) := by
  simp only [residuals,List.map_flatMap,ZeroTest.eval_residuals,map,Function.comp_def,
    eval_add,bits,liftBit,apply_ite (eval t),eval_one,eval_zero]

end Uxn.ZK.Proof.Universal.Cpu.Tests
