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

end Uxn.ZK.Proof.Universal
