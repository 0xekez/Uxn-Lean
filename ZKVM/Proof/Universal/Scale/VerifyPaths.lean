import ZKVM.Proof.Universal.Scale.Oracle

/-! Read Fiat–Shamir messages and authenticate one Merkle path at a
time. Retained journal keys capture only a delayed payload for leaves,
byte arrays for branch digests and the shared prefix for messages. -/
namespace Uxn.ZK.Proof.Universal.Scale
open Protocol RO Codec
variable {S : Type} (db : Store S)

namespace Inspect

private def challenge (n : Nat) (c : Commit) (ms : Prefix) :=
  db.read (c.width n) (Journal.frame fun _ => Protocol.frame n c ms)

private theorem challenge_eq (n : Nat) (c : Commit) (ms : Prefix) :
    Same db (challenge db n c ms) (Protocol.request n c ms) :=
  db.read_eq _ _

def messages (n : Nat) : List Commit → StateM S Prefix
  | [] => pure []
  | c::cs => do
    let ms ← messages n cs
    return ⟨c,← challenge db n c ms⟩ :: ms

theorem messages_eq (n : Nat) (cs : List Commit) :
    Same db (messages db n cs) (Protocol.replay n cs) := by
  induction cs with
  | nil => exact result db []
  | cons c cs ih =>
    rw [messages,Protocol.replay]
    exact ih.bind fun _ => (challenge_eq db _ _ _).bind fun _ => result db _

def data (p : Pkt) (_ : Unit) := (p.path ()).data

/-- Compute the fingerprint from the live path. The key itself is
available later via the delayed packet, without retaining this path. -/
@[noinline] private def leaf (n : Nat) (p : Pkt) (q : Merkle.Path p.query.height)
    (eq : q = p.path ()) : Journal.Frame :=
  ⟨fun _ => Merkle.frame n p.query.tree (.leaf (data p ())),
    Journal.leafIndex p.query.tree q.data,by rw [eq,Journal.bucket_leaf]; rfl⟩

private def sibling (n id : Nat) (right : Bool) (a b : Bits) : StateM S Bits :=
  if right then db.read n (branch n id (shrink b) (shrink a))
  else db.read n (branch n id (shrink a) (shrink b))

private theorem sibling_eq (n id : Nat) (right : Bool) (a b : Bits) :
    Same db (sibling db n id right a b) (Merkle.hash n id (Merkle.join right a b)) := by
  intro s
  cases right <;> simp only [sibling,Bool.false_eq_true,if_false,if_true]
  · simpa only [branch,Journal.frame,expand_shrink] using!
      db.read_eq n (branch n id (shrink a) (shrink b)) s
  · simpa only [branch,Journal.frame,expand_shrink] using!
      db.read_eq n (branch n id (shrink b) (shrink a)) s

private def walk (n id : Nat) (key : Journal.Frame) :
    {h : Nat} → Merkle.Index h → Merkle.Path h → StateM S Bits
  | _, _, .leaf _ => db.read n key
  | _, i, .next child other => do
    let d ← walk n id key (fun j => i j.succ) child
    sibling db n id (i 0) d other

private theorem walk_eq (n id : Nat) (key : Journal.Frame)
    {h : Nat} (i : Merkle.Index h) (q : Merkle.Path h)
    (eq : key.get () = Merkle.frame n id (.leaf q.data)) :
    Same db (walk db n id key i q) (Merkle.walk n id i q) := by
  induction q with
  | leaf x =>
    intro s
    simpa only [eq] using! db.read_eq n key s
  | next child other ih =>
    rw [walk,Merkle.walk]
    exact (ih _ eq).bind fun _ => sibling_eq db _ _ _ _ _

@[noinline] def packet (n : Nat) (cs : List Commit) (p : Pkt) : StateM S Bool := do
  let some c := cs[p.query.position]? | return false
  let q := p.path ()
  let key := leaf (3*n) p q rfl
  return (← walk db (3*n) p.query.tree key p.query.index q) == c.root

theorem packet_eq (n : Nat) (cs : List Commit) (p : Pkt) :
    Same db (packet db n cs p) (p.expand.check n cs) := by
  simp only [packet,Packet.check,Pkt.expand]
  cases cs[p.query.position]? with
  | none => exact result db false
  | some c => exact (walk_eq db _ _ _ _ _ rfl).bind fun _ => result db _

/-- Do not short-circuit on failure. Later oracle calls are part of the
specified verification, including for arbitrary forged transcripts. -/
def loopPackets (n : Nat) (cs : List Commit) : List Pkt → Bool → S → Bool × S
  | [], ok, s => (ok,s)
  | p::ps, ok, s =>
    let y := packet db n cs p s
    loopPackets n cs ps (ok && y.1) y.2

private theorem loop_eq (n : Nat) (cs : List Commit) (ps : List Pkt) (ok : Bool) (s : S) :
    let y := loopPackets db n cs ps ok s
    let z := Protocol.checkAll n cs (ps.map Pkt.expand) (db.oracle s)
    (y.1,db.oracle y.2) = (ok && z.1,z.2) := by
  induction ps generalizing ok s with
  | nil => exact (congrArg (fun a => (a,db.oracle s)) (Bool.and_true ok).symm)
  | cons p ps ih =>
    simp only [loopPackets,List.map_cons,Protocol.checkAll]
    rw [ih]
    let k := p.expand.check n cs (db.oracle s)
    let z := Protocol.checkAll n cs (ps.map Pkt.expand) k.2
    change _ = (ok && (k.1 && z.1),z.2)
    unfold z k
    rw [← packet_eq db n cs p s,Bool.and_assoc]

def checkAll (n : Nat) (cs : List Commit) (ps : List Pkt) : StateM S Bool :=
  loopPackets db n cs ps true

theorem checkAll_eq (n : Nat) (cs : List Commit) (ps : List Pkt) :
    Same db (checkAll db n cs ps) (Protocol.checkAll n cs (ps.map Pkt.expand)) := by
  intro s
  simpa only [Bool.true_and] using! loop_eq db n cs ps true s

end Inspect
end Uxn.ZK.Proof.Universal.Scale
