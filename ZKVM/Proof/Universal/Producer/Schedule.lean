import ZKVM.Proof.Universal.Producer.Public
import ZKVM.Proof.Universal.Issue.Inputs

/-! Combine the producer's random tape template and verified matrix
compiler with deterministic issuance of the authenticated transcript. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Drawing

structure Issuance : Prop where
  issue : ∀ {I : Type} {e : Source I} {u : Env I} {n c h k l s : I → Nat}
      {v : Circuits n c h k l s} {t : Witness c h k l} {r : Randomness c h k l s} {tag : I → Bits}
      (g : I → Oracle), Shape e u n c h k l s → Stream.Produces e tag →
      Material e u c h k l s r → (∀ i j x, ((r i).salt j x).length ≤ 3*n i) →
      Locations e u v → Private e u v t r →
      Issued e .readOnly g tag (fun i => (v i).prove (tag i) (t i) (r i) (g i))
  imitate : ∀ {I : Type} {e : Source I} {u : Env I} {n c h k l s : I → Nat}
      {v : Circuits n c h k l s} {r : Randomness c h k l s} {tag d : I → Bits}
      (g : I → Oracle), Shape e u n c h k l s → Stream.Produces e tag →
      Material e u c h k l s r → (∀ i j x, ((r i).salt j x).length ≤ 3*n i) →
      Locations e u v → Public e u v r d → Computes u d →
      (∀ i, (d i).length = Privacy.mixBits (n i) (c i) (h i) (k i+l i) (s i)) →
      Issued e .simulation g tag
        (fun i => Privacy.simulateWith (v i) (r i) (tag i) (d i) (g i))

variable {I : Type} {e : Source I} {u : Env I} {n c h k l s : I → Nat}
    {v : Circuits n c h k l s} {t : Witness c h k l} {tag out : I → Bits}

set_option maxHeartbeats 800000 in
theorem scheduleProver (run : Issuance) (p : Shape e u n c h k l s) (text : Stream.Produces e tag)
    (output : Stream.Produces e out) (slots : Locations e u v) (gates : Gates e u v)
    (trace : Assignment e u t) :
    Scheduled e (fun i r g => proofBytes (tag i) (out i)
      ((v i).prove (tag i) (t i) (Circuit.random (n i) (c i) (h i) (k i) (l i) (s i) r) g)) := by
  have plan := Entropy.plan p
  have link := plan.link
  have access := Compute.Access.map u (fun i : Trial I => i.1)
  have q := p.pull link (p.params.pull link) access
  have m := (supplied p).material q
  have matrices := privateMatrices (gates.pull link access) q (trace.pull link access) m
  have done := run.issue (fun i => i.2.2) q (text.pull link) m
    (fun i => Circuit.salt_size i.2.1) (slots.pull link access) matrices
  apply Scheduled.congr (Drawing.receipt (label := tag) plan output done)
  intro i r g
  exact congrArg (proofBytes (tag i) (out i)) rfl

set_option maxHeartbeats 800000 in
theorem scheduleSimulator (run : Issuance) (p : Shape e u n c h k l s)
    (text : Stream.Produces e tag) (slots : Locations e u v) (gates : Gates e u v) :
    Scheduled e (fun i r g => publicBytes (tag i) ((v i).simulate (tag i) r g)) .simulation := by
  have plan := Entropy.plan p
  have link := plan.link
  have fresh := supplied p
  have small := (p.params.size p.challenge.bound).map (fun i : Trial I => i.1)
  obtain ⟨z,sub,read,bits⟩ := (p.params.pull link).extend fresh.challenge
    (by simpa only [Privacy.choose,List.length_ofFn] using! small)
  have access := (Compute.Access.map u (fun i : Trial I => i.1)).trans read
  have q := p.pull link sub access
  have m := fresh.material q
  have matrices := publicMatrices (gates.pull link access) q m bits
  have done := run.imitate (fun i => i.2.2) q (text.pull link) m
    (fun i => Circuit.salt_size i.2.1) (slots.pull link access) matrices bits
    (fun _ => List.length_ofFn)
  apply Scheduled.congr (Drawing.publicReceipt (label := tag) plan done)
  intro i r g
  exact congrArg (publicBytes (tag i)) rfl

end Uxn.ZK.Proof.Universal.Producer
