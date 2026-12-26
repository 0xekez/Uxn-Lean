import ZKVM.Proof.Universal.Trace
import ZKVM.Proof.Universal.Cpu
import ZKVM.Proof.Universal.MemoryPackets
import ZKVM.Proof.Universal.BatchRule

/-! The UXN front end uses the verified CPU. Every host step fits the
thirteen memory slots allocated to one trace row. -/
namespace Uxn.ZK.Proof.Universal

def execution : Front Trace := front cpu_correct

theorem Bus.record_then (p : Bus α) (k : α → β) (m : Store) :
    (p.bind fun x => .done (k x)).record m = p.record m := by
  induction p generalizing m with
  | done => rfl
  | read _ _ ih => exact congrArg (_ :: ·) (ih _ _)
  | write _ _ _ ih => exact congrArg (_ :: ·) (ih _)

theorem host_access (q : Control) (m : Store) : ((host cpu q).record m).length ≤ 13 := by
  obtain ⟨r,phase⟩ := q
  cases phase with
  | evaluating k =>
    simp only [host, Bus.record_then]
    exact cpu_access r m
  | delivering => exact of_decide_eq_true rfl
  | console => exact of_decide_eq_true rfl

end Uxn.ZK.Proof.Universal
