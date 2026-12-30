import ZKVM.Proof.Seed.Blocks
import ZKVM.Proof.Universal.Processor.Uxn
import ZKVM.Proof.Universal.Scale.VerifyIndexed
import ZKVM.Proof.Universal.Codec.Decode
import ZKVM.Proof.Universal.Fast

/-! Verify a packed receipt with a fixed function on keys. Challenges
use the public prefix, and each Merkle opening is decoded on demand.
No answer table or source of fresh bits is needed. -/
namespace Uxn.ZK.Proof.Seed
open Universal Protocol Codec RO

variable (H : Blocks)

namespace Checking

def messages (n : Nat) (cs : List Commit) : Prefix :=
  cs.foldr (fun c ms => ⟨c,H.batch (c.width n) (Protocol.frame n c ms)⟩ :: ms) []

theorem resolve_messages (n : Nat) (cs : List Commit) :
    Resolves H.bit (Protocol.replay n cs) (messages H n cs) := by
  induction cs with
  | nil => exact .pure H.bit []
  | cons c cs ih =>
    rw [Protocol.replay]
    apply ih.bind
    apply (H.resolve (c.width n) (Protocol.frame n c (messages H n cs))).bind
    exact .pure H.bit _

private def walk (n id : Nat) : {h : Nat} → Merkle.Index h → Merkle.Path h → Bits
  | _, _, .leaf data => H.batch n (Merkle.frame n id (.leaf data))
  | _, i, .next child sibling =>
    let d := walk n id (fun j => i j.succ) child
    H.batch n (Merkle.frame n id (Merkle.join (i 0) d sibling))

private theorem resolve_walk (n id : Nat) {h : Nat} (i : Merkle.Index h) (p : Merkle.Path h) :
    Resolves H.bit (Merkle.walk n id i p) (walk H n id i p) := by
  induction p with
  | leaf => exact H.resolve _ _
  | next child sibling ih =>
    rw [Merkle.walk,walk]
    apply (ih _).bind
    exact H.resolve _ _

private def packet (n : Nat) (cs : List Commit) (p : Pkt) : Bool :=
  match cs[p.query.position]? with
  | none => false
  | some c => walk H (3*n) p.query.tree p.query.index (p.path ()) == c.root

private theorem resolve_packet (n : Nat) (cs : List Commit) (p : Pkt) :
    Resolves H.bit (p.expand.check n cs) (packet H n cs p) := by
  simp only [Packet.check,Pkt.expand,packet]
  cases cs[p.query.position]? with
  | none => exact .pure H.bit false
  | some c =>
    apply (resolve_walk H (3*n) p.query.tree p.query.index (p.path ())).bind
    exact .pure H.bit _

private theorem resolve_packets (n : Nat) (cs : List Commit) (ps : List Pkt) :
    Resolves H.bit (Protocol.checkAll n cs (ps.map Pkt.expand)) (ps.all (packet H n cs)) := by
  induction ps with
  | nil => exact .pure H.bit true
  | cons p ps ih =>
    rw [List.map_cons,Protocol.checkAll,List.all_cons]
    apply (resolve_packet H n cs p).bind
    apply ih.bind
    exact .pure H.bit _

variable {n c h k l s : Nat} (v : Circuit n c h k l s)

/-- With fixed replies the verifier can reject on the first bad opening. -/
def authenticate (label : Bits) (b : Bundle) : Bool :=
  b.packets.all (packet H n b.commits) &&
    Scale.Inspect.test v label (messages H n b.commits) b.packets

theorem resolve_authenticate (label : Bits) (b : Bundle) :
    Resolves H.bit (Protocol.verify n (v.check label) b.expand) (authenticate H v label b) := by
  unfold Protocol.verify Bundle.expand authenticate
  apply (resolve_messages H n b.commits).bind
  apply (resolve_packets H n b.commits b.packets).bind
  rw [Scale.Inspect.test_eq]
  exact .pure H.bit _

end Checking

def verify (n : Nat) (x : PublicInput) (z : Receipt) : Bool :=
  let h := Limits.depth n x
  let bound := Fri.Budget.bytes n h (uxn.F n x z.output).width (uxn.width n x z.output) 14 (h+1)
  decide (z.proofBytes.size ≤ bound) &&
    let label := Protocol.statement (x,z.output)
    match Codec.decode label z.proofBytes with
    | none => false
    | some b => Checking.authenticate H (uxn.circuit n x z.output) label b

theorem matches_verify (n : Nat) (x : PublicInput) (z : Receipt) :
    Matches H.bit (Universal.check uxn.argument n x z) (verify H n x z) := by
  unfold Universal.check verify
  simp only [receive,← Codec.decode_eq]
  cases Codec.decode (Protocol.statement (x,z.output)) z.proofBytes with
  | none => exact ⟨[],fun _ _ => by rw [Bool.and_false]; rfl⟩
  | some b =>
    rw [Bool.and_comm]
    exact (Checking.resolve_authenticate H (uxn.circuit n x z.output)
      (Protocol.statement (x,z.output)) b).matches.map (fun a => a && _)

end Uxn.ZK.Proof.Seed
