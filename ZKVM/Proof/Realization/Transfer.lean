import ZKVM.Proof.Realization.Draws
import ZKVM.Proof.Uniform.Choose
import ZKVM.Proof.Protocol.Clock

/-! Align the joint distributions of the output and oracle after a request. -/
namespace Uxn.ZK.Proof.Realization
open Uniform Code Finset Proximity

def Aligned (P Q : Producer) := ∀ n r, Draws (P n r) (Q n r)

private theorem bounded (l : Nat) (f : Bits → Nat) :
    ∃ b, ∀ x : Bits, x.length ≤ l → f x ≤ b := by
  let size := fun i : Fin (l+1) =>
    univ.sup (fun t : VectorBits i.val => f (List.ofFn t))
  refine ⟨univ.sup size,fun x hx => ?_⟩
  let i : Fin (l+1) := ⟨x.length,Nat.lt_succ_of_le hx⟩
  have le : f (List.ofFn x.get) ≤ size i :=
    le_sup (f := fun t : VectorBits i.val => f (List.ofFn t)) (mem_univ x.get)
  rw [List.ofFn_get] at le
  exact le.trans (le_sup (mem_univ i))

end Uxn.ZK.Proof.Realization
