import ZKVM.ZK
import ZKVM.Interpreter.Dispatch

/-! Specialize instruction dispatch while preserving the exact host transition. -/

namespace Uxn.ZK.Interpreter

def fastHost (vm : Uxn.State) (s : Host.State) : Host.Action (Outcome × Host.State) :=
  match fastStep vm with
  | .done result => .step (result, s)
  | .request r vm k => s.respond vm.mem r fun reply t => (k reply, t)

theorem fastHost_eq : fastHost = Host.step := by
  funext vm s
  rw [fastHost, fastStep_eq]
  rfl

def fastNext (s : Host.State) : Option (Host.Action Host.State) :=
  match s.control with
  | .evaluating after =>
    some ((fastHost s.vm s).map fun (result, t) => t.resume after result)
  | _ => s.next

theorem fastNext_eq : fastNext = Host.State.next := by
  funext s
  rw [fastNext, fastHost_eq]
  cases e : s.control with
  | evaluating => rw [Host.State.next, e]
  | _ => rfl

end Uxn.ZK.Interpreter
