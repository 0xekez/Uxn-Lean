import ZKVM.Proof.Stack.Loop

/-!
Output growth in a block is bounded by its transitions. This lets
us infer space bounds for all intermediate computations directly
from their running times.
-/
namespace Uxn.ZK.Proof.Compiler
open Uxn.ZK.Proof.Cost

private theorem edit_le (x : Bits) (e : Edit) : (edit e x).length ≤ x.length+1 := by
  cases e <;> simp [edit]
  omega

theorem Block.Walk.growth {A : Type} {p : Block A} {mode : Access} {n : Nat}
    {i j : p.State ⊕ A} {c d : Config} (walk : p.Walk mode i c n j d) :
    d.store.io.length ≤ c.store.io.length + n := by
  induction walk with
  | done => exact le_rfl
  | @next u b m _ _ q a step _ ih =>
    have one : b.store.io.length ≤ a.store.io.length+1 := by
      cases act : p.step q a.store.tops (a.tape 0) with
      | move j e =>
        rw [act,Action.advance] at step
        cases step
        exact edit_le _ _
      | query k prog =>
        rw [act,Action.advance] at step
        split at step <;> cases step
        exact Nat.le_succ _
    omega

theorem Routine.Carries.growth {p : Routine Unit} {n : Nat} {x y : Bits}
    (h : p.Carries x n y) : y.length ≤ x.length+n := by
  have le := Block.Walk.growth ((h [] [] []).runs .readOnly (fun _ => false)
    { tape := fun _ => false })
  simpa only [List.append_nil] using le

end Uxn.ZK.Proof.Compiler
