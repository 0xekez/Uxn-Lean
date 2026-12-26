import Mathlib.Logic.Equiv.Fin.Basic

/-! Explicit, executable numbering of bits in sums and products.
Only bit positions are numbered. No enumeration of machine states
or private input values is needed. -/
namespace Uxn.ZK.Proof.Logic

structure Numbering (I : Type) where
  size : Nat
  index : I ≃ Fin size

namespace Numbering
variable {I J : Type}

def unit : Numbering Unit := ⟨1,⟨fun _ => 0,fun _ => (),fun _ => rfl,fun i => (Fin.eq_zero i).symm⟩⟩

def fin (n : Nat) : Numbering (Fin n) := ⟨n,Equiv.refl _⟩

def word (n : Nat) : Numbering (BitVec n) :=
  ⟨2^n,⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩⟩

def sum (p : Numbering I) (q : Numbering J) : Numbering (I ⊕ J) :=
  ⟨p.size+q.size,(Equiv.sumCongr p.index q.index).trans finSumFinEquiv⟩

def prod (p : Numbering I) (q : Numbering J) : Numbering (I × J) :=
  ⟨p.size*q.size,(Equiv.prodCongr p.index q.index).trans finProdFinEquiv⟩

end Numbering
end Uxn.ZK.Proof.Logic
