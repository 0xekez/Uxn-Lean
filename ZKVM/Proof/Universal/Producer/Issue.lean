import ZKVM.Proof.Universal.Producer.Family
import ZKVM.Proof.Universal.Issue.Public

namespace Uxn.ZK.Proof.Universal

theorem Producer.issuance : Producer.Issuance where
  issue := Producer.issue
  imitate := Producer.imitate

theorem Processor.machines (p : Processor) (shape : p.family.Shape)
    (layout : p.family.Layout) (gates : p.family.GateStreams)
    (trace : p.family.WitnessStream) : Programs execution p.argument :=
  p.programs Producer.issuance shape layout gates trace

end Uxn.ZK.Proof.Universal
