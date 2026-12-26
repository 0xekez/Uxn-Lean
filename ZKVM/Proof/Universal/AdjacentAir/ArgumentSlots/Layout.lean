import ZKVM.Proof.Universal.AdjacentAir.ArgumentSlots.Pack
import ZKVM.Proof.Universal.AdjacentAir.Path
import ZKVM.Proof.Universal.BatchRule

/-! A field-valued base column and the before/after product columns
suffice. The final equality uses only the true public argument packets
and a power of the challenge accounting for inactive rows. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots
open Geometry Proximity Cpu.Air Arguments Polynomial Adjacent
variable {c h : Nat} {x : PublicInput}

def expected (f : Binary) (x : PublicInput) (h : Nat) :=
  (padding (2^h) (table x)).map (encode f x.logSteps)

def terminal (f : Binary) (x : PublicInput) (h : Nat) (z : f.K) :=
  let xs := table x
  product z (xs.map (pack f x.logSteps)) * z^(2^h-xs.length)

theorem terminal_eq (f : Binary) (x : PublicInput) (h : Nat) (z : f.K) :
    terminal f x h z = product z (expected f x h) := by
  simp [terminal,expected,padding,product,Function.comp_def,encode,List.prod_replicate]

def body (c h : Nat) (z : Scalar c h) : Block (Scalar c h) 3 (budget h) 2 where
  run _ r := [r 2 - r 1 * (z-r 0)]
  count := 1
  bounded _ _ := Nat.le_refl _
  degree p low := by
    refine ⟨[p 2 - p 1 * (C z-p 0)],?_,?_⟩
    · intro q mem
      obtain rfl := List.mem_singleton.mp mem
      rw [two_mul]
      exact degree_sub ((low 2).trans (Nat.le_add_right _ _))
        (natDegree_mul_le.trans (Nat.add_le_add (low 1) (degree_sub (by simp) (low 0))))
    · intro t
      simp

def pin (c h : Nat) (i : Fin 3) (y : Scalar c h) : Block (Scalar c h) 3 (budget h) 1 where
  run _ r := [r i - y]
  count := 1
  bounded _ _ := Nat.le_refl _
  degree p low := by
    refine ⟨[p i - C y],?_,?_⟩
    · intro q mem
      obtain rfl := List.mem_singleton.mp mem
      rw [one_mul]
      exact degree_sub (low _) (by simp)
    · intro t
      simp

def layout (c h : Nat) (x : PublicInput) (z : Scalar c h) : Layout c h 3 1 :=
  let last := terminal (FieldAt c h) x h z
  ⟨body c h z,pin c h 1 1,pin c h 2 last,Port.pick (fun _ => 1),Port.pick (fun _ => 2)⟩

theorem count (c h : Nat) (x : PublicInput) (z : Scalar c h) :
    (layout c h x z).air.count = 3 := rfl

abbrev Before (c h : Nat) := Matrix c h 1
abbrev After (c h : Nat) := Matrix c h 2

def value (b : Before c h) (n : Fin (2^h)) := read b n 0
def left (a : After c h) (n : Fin (2^h)) := read a n 0
def right (a : After c h) (n : Fin (2^h)) := read a n 1

def Connected (a : After c h) :=
  left a (Adjacent.start h) = 1 ∧
    ∀ (i : Fin (2^h)) (next : i.val + 1 < 2^h), right a i = left a ⟨i.val+1,next⟩

theorem valid_iff (x : PublicInput) (z : Scalar c h) (b : Before c h) (a : After c h) :
    (layout c h x z).air.Valid (Fin.append b a) ↔ Connected a ∧
      Accumulates z (List.ofFn (value b)) (List.ofFn (right a)) 1
        (product z (expected (FieldAt c h) x h)) := by
  rw [Layout.valid_iff,Layout.Sequential,← terminal_eq]
  simp only [layout,body,pin,Port.pick,Vanish,List.forall_mem_singleton,sub_eq_zero]
  constructor
  · rintro ⟨update,init,last,link⟩
    have ok : Connected a := ⟨init,fun i next => congrFun (link i next) 0⟩
    exact ⟨ok,(scan_iff z _ _ (left a) _ ok.1 ok.2).mpr ⟨update,last⟩⟩
  · rintro ⟨ok,scan⟩
    obtain ⟨update,last⟩ := (scan_iff z _ _ (left a) _ ok.1 ok.2).mp scan
    exact ⟨update,ok.1,last,fun i next => funext fun _ => ok.2 i next⟩

def test (x : PublicInput) (b : Before c h) : Batch.Check (Scalar c h) :=
  .permutation (List.ofFn (value b)) (expected (FieldAt c h) x h)

theorem test_size (bound : (table x).length ≤ 2^h) (b : Before c h) :
    (test x b).size = 2^h := by
  simp only [test,Batch.Check.size,List.length_ofFn,expected,padding,List.length_map,
    List.length_append,List.length_replicate]
  omega

theorem permutation {z : Scalar c h} {b : Before c h} {a : After c h}
    (valid : (layout c h x z).air.Valid (Fin.append b a)) (safe : (test x b).SoundAt z) :
    (List.ofFn (value b)).Perm (expected (FieldAt c h) x h) :=
  safe ((scan_law _).2 _ _ _ _ ((valid_iff x z b a).mp valid).2)

end Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots
