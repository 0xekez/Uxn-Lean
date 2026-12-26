import ZKVM.Proof.Universal.AdjacentAir.Slots.Kernel
import ZKVM.Proof.Universal.Cpu.AluLayout

/-! Packing the CPU's 16 multiplication stages. One physical row carries
the two operands, published result, current 48-bit advice, 32-bit incoming
sum, one selected factor bit and 32 shifted partial-product bits. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Slots.Product
open Cpu.Air Cpu.Layout Proximity
variable {R S : Type}

structure Shared (R : Type) where
  x : Lane R 16
  y : Lane R 16
  product : Lane R 32

structure Row (R : Type) where
  shared : Shared R
  stage : Cpu.Air.Mul.Stage R 16
  acc : Lane R 32
  bit : R
  shifted : Lane R 32

def shared : Cpu.Layout R 64 (Shared R) :=
  (pair (word 16) (pair (word 16) (word 32))).trans
    ⟨fun ⟨x,y,p⟩ => ⟨x,y,p⟩,fun v => (v.x,v.y,v.product),fun _ => rfl,fun _ => rfl⟩

def Shared.map (f : R → S) (v : Shared R) : Shared S :=
  ⟨f ∘ v.x,f ∘ v.y,f ∘ v.product⟩

def Row.map (f : R → S) (r : Row R) : Row S :=
  ⟨r.shared.map f,r.stage.map f,f ∘ r.acc,f r.bit,f ∘ r.shifted⟩

variable [CommRing R]

def Row.advance (r : Row R) := Add.output r.acc r.shifted 0 r.stage.carry

def Row.residuals (r : Row R) :=
  (List.ofFn fun i => r.stage.term i - r.shared.x i * r.bit) ++
    Add.residuals r.acc r.shifted 0 r.stage.carry

def Valid (v : Fin 16 → Row R) : Prop :=
  (∀ i, Vanish (v i).residuals ∧ (v i).bit = (v i).shared.y i ∧
    (v i).shifted = Cpu.Air.Mul.pad i.val (v i).stage.term) ∧
  (v 0).acc = (fun _ => 0) ∧
  (v 15).advance = (v 15).shared.product ∧
  ∀ i : Fin 15, (v i.castSucc).shared = (v i.succ).shared ∧ (v i.castSucc).advance = (v i.succ).acc

def advice (v : Fin 16 → Row R) : Cpu.Air.Mul.Columns R 16 := fun i => (v i).stage

def encode (x y : Lane R 16) (w : Cpu.Air.Mul.Columns R 16) (i : Fin 16) : Row R where
  shared := ⟨x,y,Cpu.Air.Mul.output x y w⟩
  stage := w i
  acc := (Cpu.Air.Mul.stages x y w i.val).2
  bit := y i
  shifted := Cpu.Air.Mul.pad i.val (w i).term

private theorem advance (x y : Lane R 16) (w : Cpu.Air.Mul.Columns R 16) (i : Fin 16) :
    (encode x y w i).advance = (Cpu.Air.Mul.stages x y w (i.val+1)).2 := by
  rw [Cpu.Air.Mul.stages,dif_pos i.isLt]
  rfl

private theorem each (x y : Lane R 16) (w : Cpu.Air.Mul.Columns R 16) (n : Nat) (bound : n ≤ 16) :
    Vanish (Cpu.Air.Mul.stages x y w n).1 ↔ ∀ i : Fin 16, i.val < n → Vanish (encode x y w i).residuals := by
  induction n with
  | zero => simp [Cpu.Air.Mul.stages,Vanish]
  | succ n ih =>
    have lt : n < 16 := bound
    rw [Cpu.Air.Mul.stages,dif_pos lt]
    change Vanish ((encode x y w ⟨n,lt⟩).residuals ++ (Cpu.Air.Mul.stages x y w n).1) ↔ _
    rw [vanish_append,ih lt.le]
    constructor
    · rintro ⟨last,prev⟩ i small
      by_cases hi : i.val = n
      · rw [show i = ⟨n,lt⟩ from Fin.ext hi]
        exact last
      exact prev i (by omega)
    · exact fun all => ⟨all _ (Nat.lt_succ_self n),fun i hi => all i (by omega)⟩

theorem encode_iff (x y : Lane R 16) (w : Cpu.Air.Mul.Columns R 16) :
    Valid (encode x y w) ↔ Vanish (Cpu.Air.Mul.residuals x y w) := by
  rw [Cpu.Air.Mul.residuals,each x y w 16 le_rfl]
  constructor
  · intro valid i _
    exact (valid.1 i).1
  · intro ok
    refine ⟨fun i => ⟨ok i i.isLt,rfl,rfl⟩,rfl,advance x y w 15,?_⟩
    exact fun i => ⟨rfl,advance x y w i.castSucc⟩

theorem Valid.shared_eq {v : Fin 16 → Row R} (ok : Valid v) (i : Fin 16) :
    (v i).shared = (v 0).shared := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (ok.2.2.2 i).1.symm.trans ih

theorem Valid.acc_eq {v : Fin 16 → Row R} (ok : Valid v) (i : Fin 16) :
    (v i).acc = (Cpu.Air.Mul.stages (v 0).shared.x (v 0).shared.y (advice v) i.val).2 := by
  induction i using Fin.induction with
  | zero => exact ok.2.1
  | succ i ih =>
    rw [← (ok.2.2.2 i).2]
    change (v i.castSucc).advance =
      (Cpu.Air.Mul.stages (v 0).shared.x (v 0).shared.y (advice v) (i.castSucc.val+1)).2
    rw [← advance,Row.advance,ih,(ok.1 i.castSucc).2.2]
    rfl

theorem Valid.out_eq {v : Fin 16 → Row R} (ok : Valid v) :
    (v 0).shared.product = Cpu.Air.Mul.output (v 0).shared.x (v 0).shared.y (advice v) := by
  have eq : (v 15).advance = (v 0).shared.product :=
    ok.2.2.1.trans (congrArg Shared.product (ok.shared_eq 15))
  rw [← eq,Row.advance,ok.acc_eq,(ok.1 15).2.2]
  exact advance _ _ _ 15

theorem Valid.decode {v : Fin 16 → Row R} (ok : Valid v) :
    v = encode (v 0).shared.x (v 0).shared.y (advice v) := by
  funext i
  have bit := (ok.1 i).2.1
  rw [ok.shared_eq i] at bit
  conv_lhs => rw [show v i =
    Row.mk (v i).shared (v i).stage (v i).acc (v i).bit (v i).shifted from rfl]
  rw [ok.shared_eq i,ok.acc_eq,bit,(ok.1 i).2.2]
  simp only [encode,advice,← ok.out_eq]

theorem valid_iff (v : Fin 16 → Row R) :
    Valid v ↔ ∃ x y w, Vanish (Cpu.Air.Mul.residuals x y w) ∧ v = encode x y w := by
  constructor
  · intro ok
    refine ⟨_,_,_,(encode_iff ..).mp ?_,ok.decode⟩
    rw [← ok.decode]
    exact ok
  · rintro ⟨x,y,w,pass,rfl⟩
    exact (encode_iff ..).mpr pass

/-- Direct witness construction from the operand bits avoids computing
earlier rows when extracting one physical row. -/
def honest (f : Binary) (x y : Word) (i : Fin 16) : Row f.K where
  shared := ⟨bits _ x,bits _ y,bits _ (Cpu.Air.Mul.wide x * Cpu.Air.Mul.wide y)⟩
  stage := Cpu.Air.Mul.honestStage f x y i
  acc := bits _ (Cpu.Air.Mul.prefixProduct x y i.val)
  bit := bits f.K y i
  shifted := Cpu.Air.Mul.pad i.val (Cpu.Air.Mul.honestStage f x y i).term

theorem honest_eq (f : Binary) (x y : Word) :
    honest f x y = encode (bits f.K x) (bits f.K y) (Cpu.Air.Mul.honest f x y) := by
  funext i
  have ok := (Cpu.Air.Mul.correct f x y _).mpr rfl
  simp only [honest,encode,Cpu.Air.Mul.product f x y _ ok,(Cpu.Air.Mul.stages_honest f x y i.val i.isLt.le).2]
  rfl

theorem honest_valid (f : Binary) (x y : Word) : Valid (honest f x y) := by
  rw [honest_eq,encode_iff,Cpu.Air.Mul.correct]

end Uxn.ZK.Proof.Universal.AdjacentAir.Slots.Product
