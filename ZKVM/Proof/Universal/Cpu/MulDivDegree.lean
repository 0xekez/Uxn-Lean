import ZKVM.Proof.Universal.Cpu.MulDiv

namespace Uxn.ZK.Proof.Universal.Cpu.Air.MulDiv
open Polynomial
variable {R : Type} {n : Nat}

def Columns.map {S : Type} (g : R → S) (w : Columns R n) : Columns S n :=
  ⟨g ∘ w.factor,g ∘ w.remainder,
    ⟨Mul.map g w.aux.product,g ∘ w.aux.plus,g ∘ w.aux.cmp,g ∘ w.aux.zero,g w.aux.divideByZero⟩⟩

def Small [CommRing R] (d : Nat) (w : Columns R[X] n) :=
  Bounded d w.factor ∧ Bounded d w.remainder ∧ (∀ i, (w.aux.product i).Bounded d) ∧
  Bounded d w.aux.plus ∧ Bounded d w.aux.cmp ∧ Bounded d w.aux.zero ∧
  w.aux.divideByZero.natDegree ≤ d

end Uxn.ZK.Proof.Universal.Cpu.Air.MulDiv
