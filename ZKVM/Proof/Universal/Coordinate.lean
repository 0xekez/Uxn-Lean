import ZKVM.Proof.Proximity.Cube

/-! Descend a bit index by one position. The specialized boolean
operation avoids recursively evaluating every smaller index when a
basis or a Merkle path contains a chain of leading coordinates. -/
namespace Uxn.ZK.Proof.Universal
open Proximity

def prepend {h : Nat} (b : Bool) (i : VectorBits h) : VectorBits (h+1) :=
  fun j => if zero : j.val = 0 then b else i ⟨j.val-1, by omega⟩

theorem prepend_eq {h : Nat} (b : Bool) (i : VectorBits h) :
    prepend b i = Fin.cons b i := by
  funext j
  cases j using Fin.cases <;> simp [prepend]

@[csimp] theorem push_fast : @Cube.push = @prepend := by
  funext h b i
  exact (prepend_eq b i).symm

end Uxn.ZK.Proof.Universal
