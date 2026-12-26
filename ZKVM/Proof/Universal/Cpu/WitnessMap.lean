import ZKVM.Proof.Universal.Cpu.WitnessBits

namespace Uxn.ZK.Proof.Universal.Cpu.WitnessBits
open Cpu.Air Proximity AdjacentAir.Slots
variable (f : Binary)

private theorem write_set {R : Type} (p : Body R) (w : Air.Mul.Columns R 16) :
    (p.setProduct w).write = p.write := rfl

private theorem map_set {R S : Type} (g : R → S) (p : Body R) (w : Air.Mul.Columns R 16) :
    (p.setProduct w).map g = (p.map g).setProduct (Air.Mul.map g w) := rfl

theorem write (p : Body B) : embed f ∘ p.write = (p.map (embed f)).write := by
  rw [← Body.write_read (embed f ∘ p.write),Body.read_map _ (zero f),
    ← write_set _ (Air.Mul.map (embed f) p.aux.alu.mul.aux.product)]
  rw [← map_set,Body.read_write]

theorem product_row (x y : Word) (i : Fin 16) :
    (Product.honest Binary.base x y i).map (embed f) = Product.honest f x y i := by
  have pad (a : Lane B 16) : embed f ∘ (Air.Mul.pad i.val a : Lane B 32) =
      Air.Mul.pad i.val (embed f ∘ a) := by
    funext j
    simp [Air.Mul.pad,apply_dite (embed f),zero]
  have term : embed f ∘ (Air.Mul.honestStage Binary.base x y i).term =
      (Air.Mul.honestStage f x y i).term := lane f _
  have bit : embed f (bits B y i) = bits f.K y i := flag f _
  simp only [Product.honest,Product.Row.map,Product.Shared.map,lane,stage,bit,pad,term]

theorem pack (p : Lane B 1605) (u : Product.Row B) :
    embed f ∘ Repeated.pack p u = Repeated.pack (embed f ∘ p) (u.map (embed f)) := by
  let g : Lane B 1605 × Lane B 32 × Product.Stream.Advice B →
      Lane f.K 1605 × Lane f.K 32 × Product.Stream.Advice f.K := fun ⟨p,z,a⟩ =>
    ⟨embed f ∘ p,embed f ∘ z,⟨a.stage.map (embed f),embed f ∘ a.acc,
    embed f a.bit,embed f ∘ a.shifted⟩⟩
  have lookup (p : Lane B 1750) : Repeated.cells (embed f ∘ p) = g (Repeated.cells p) := rfl
  apply Repeated.cells.injective
  rw [lookup,Repeated.pack,Repeated.pack,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem repeated (r : Regs) (xs : List Access) (t : Retire) (i : Fin 16) :
    embed f ∘ Repeated.honest Binary.base r xs t i = Repeated.honest f r xs t i := by
  unfold Repeated.honest
  cases Stream.factors r (window xs)
  simp only [pack,product_row,write,body]

theorem signals (m : SlotRouter.Mode) (v k a b t : Byte) :
    (SlotRouter.Signals.encode B m v k a b t).map (embed f) =
      SlotRouter.Signals.encode f.K m v k a b t := by
  have payload (e : Bool) (x : Byte) : embed f ∘ SlotRouter.Signals.payload B e x =
      SlotRouter.Signals.payload f.K e x := by
    cases e
    · exact funext fun _ => zero f
    · exact lane f _
  simp only [SlotRouter.Signals.encode,SlotRouter.Signals.map,flag,payload]

theorem advice (xs : List Access) (i : Fin 16) :
    embed f ∘ SlotRouter.advice B xs i = SlotRouter.advice f.K xs i := by
  rw [SlotRouter.advice,← SlotRouter.slot_map,slot]
  rfl

theorem physical (x : PageUnit.Data) (i : Fin 16) :
    embed f ∘ PageUnit.witness Binary.base x i = PageUnit.witness f x i := by
  apply PageUnit.layout.injective
  have lookup (p : Lane B PageUnit.width) :
      PageUnit.layout (embed f ∘ p) = (embed f ∘ (PageUnit.layout p).1,
        (PageUnit.layout p).2.1.map (embed f),embed f ∘ (PageUnit.layout p).2.2.1,
        (PageUnit.layout p).2.2.2.map (embed f)) := rfl
  rw [lookup,PageUnit.witness,PageUnit.witness,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [repeated,PageUnit.Data.signals,signals,advice,slot]

def bit (x : PageUnit.Data) (i : Fin 16) (j : Fin PageUnit.width) : Bool :=
  decide (PageUnit.witness Binary.base x i j = 1)

theorem bit_eq (x : PageUnit.Data) (i : Fin 16) (j : Fin PageUnit.width) :
    PageUnit.witness f x i j = liftBit (bit x i j) := (congrFun (physical f x i) j).symm

end Uxn.ZK.Proof.Universal.Cpu.WitnessBits
