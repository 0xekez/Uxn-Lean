import ZKVM.Proof.DrawMachine.Generate

/-! A common schedule for the prover and simulator builds both kinds of receipt. -/
namespace Uxn.ZK.Proof.Drawing
open Compiler Uxn.ZK.Proof.Stream Compute

def Sampled {I : Type} (e : Source I) (m : Cost.Access) (f : I → Coins → Oracle → Answer) :=
  ∃ q d, ∀ i, Samples q m (e.data i) (e.span i * (e.scale i+2)^d) (f i)

theorem Sampled.congr {I : Type} {e : Source I} {m : Cost.Access}
    {f g : I → Coins → Oracle → Answer} (a : Sampled e m f)
    (eq : ∀ i r h, f i r h = g i r h) : Sampled e m g :=
  (funext fun i => funext fun r => funext (eq i r) : f = g) ▸ a

/-- Expose the deterministic part of either producer so the same controller
can run on bits collected before the template was constructed. -/
def Scheduled {I : Type} (e : Source I) (f : I → Coins → Oracle → Answer)
    (mode : Cost.Access := .readOnly) :=
  ∃ t, ∃ plan : Written e t, ∃ y h, Calls plan.source mode (fun j => j.2.2) y h ∧
    ∀ i r g, (some (y (i,r,g)),h (i,r,g)) = f i r g

theorem Scheduled.congr {I : Type} {e : Source I} {f g : I → Coins → Oracle → Answer}
    {mode : Cost.Access} (a : Scheduled e f mode) (eq : ∀ i r h, f i r h = g i r h) :
    Scheduled e g mode :=
  (funext fun i => funext fun r => funext (eq i r) : f = g) ▸ a

theorem Scheduled.sampled {I : Type} {e : Source I} {f : I → Coins → Oracle → Answer}
    {mode : Cost.Access} (a : Scheduled e f mode) : Sampled e mode f := by
  obtain ⟨_,plan,_,_,run,eq⟩ := a
  exact Sampled.congr (plan.samples run) eq

def publicBytes (label : Bits) (z : Protocol.Transcript × Oracle) : Answer :=
  (some (Code.bits (Serial.encode label z.1)),z.2)

def proofBytes (label output : Bits) (z : Protocol.Transcript × Oracle) : Answer :=
  (some (output ++ Code.bits (Serial.encode label z.1)),z.2)

variable {I : Type} {e : Source I} {label output : I → Bits}

def Issued (e : Source I) (m : Cost.Access) (g : I → Oracle) (label : I → Bits)
    (z : I → Protocol.Transcript × Oracle) :=
  Calls e m g (fun i => Code.bits (Serial.encode (label i) (z i).1)) (fun i => (z i).2)

theorem receipt {t : I → Plan} (plan : Written e t)
    (out : Stream.Produces e output) {z : Trial I → Protocol.Transcript × Oracle}
    (run : Issued plan.source .readOnly (fun j => j.2.2) (fun j => label j.1) z) :
    Scheduled e (fun i r g =>
      proofBytes (label i) (output i) (z (i,r,g))) :=
  ⟨t,plan,_,_,Calls.map run (y := fun j => output j.1 ++ Code.bits
    (Serial.encode (label j.1) (z j).1))
    (fun _ l msg => (out.pull (plan.link.trans l)).append msg),fun _ _ _ => rfl⟩

theorem publicReceipt {t : I → Plan} (plan : Written e t)
    {z : Trial I → Protocol.Transcript × Oracle}
    (run : Issued plan.source .simulation (fun j => j.2.2) (fun j => label j.1) z) :
    Scheduled e (fun i r g => publicBytes (label i) (z (i,r,g))) .simulation :=
  ⟨t,plan,_,_,run,fun _ _ _ => rfl⟩

end Uxn.ZK.Proof.Drawing
