import ZKVM.Proof.Domain.Grid
import ZKVM.Proof.Routing.Address

/-! Converting small table indices to little-endian cube addresses. -/
namespace Uxn.ZK.Proof.Compute
variable {I : Type} {e : Env I} {n j : I → Nat}

theorem Count.half (a : Count e n) : Count e (fun i => n i / 2) := by
  refine a.iterate (fun _ t => unary (t/2)) (Count.const _ 0)
    ⟨_,a.bound,fun _ _ le => ?_⟩ ?_
  · rw [unary_length]
    exact (Nat.div_le_self ..).trans le
  intro J d f t _ k _ acc
  have q : Count d (fun j => t j / 2) := acc
  refine ((((Count.const d 2).mul q.succ).le k.succ).select q.succ q).congr fun i => ?_
  apply congrArg unary
  simp only [decide_eq_true_eq]
  split <;> omega

theorem Count.shr (a : Count e n) (k : Count e j) :
    Count e (fun i => n i / 2^j i) := by
  refine k.iterate (fun i t => unary (n i / 2^t)) (by simpa using a)
    ⟨_,a.bound,fun _ _ _ => by rw [unary_length]; exact Nat.div_le_self ..⟩ ?_
  intro J d f t _ _ _ acc
  exact (Count.half acc).congr fun _ => by simp only [Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem Count.testBit (a : Count e n) (k : Count e j) :
    Bit e (fun i => (n i).testBit (j i)) := by
  have q := a.shr k
  refine ((q.sub ((Count.const e 2).mul q.half)).eq (Count.const e 1)).congr fun i => ?_
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.mod_eq_sub_mul_div]

theorem Count.bits (a : Count e n) (k : Count e j) :
    Computes e (fun i => List.ofFn (Routing.bits (n i) (j i))) := by
  refine ofFn a _ ?_
  intro J d f t access idx
  exact (k.pull access).testBit idx

end Uxn.ZK.Proof.Compute
