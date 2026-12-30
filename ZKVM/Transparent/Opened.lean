import ZKVM.Transparent.Locate
import ZKVM.Transparent.Leaf
import ZKVM.Proof.Segmented.Verify

/-! Authenticate a parsed packet and index its leaf independently of
the sibling list. Unaligned payloads use exactly the ordinary decoder.
Repeated addresses retain the first packet even in malformed files. -/
namespace Uxn.ZK.Transparent.Locate
open Proof.Universal Proof.RO
open private Proof.Seed.Octets.start Proof.Seed.Octets.finish Proof.Seed.Octets.finish_eq
  from ZKVM.Transparent.Feed
open private Proof.Seed.Checking.walk Proof.Seed.Checking.packet from ZKVM.Proof.Seed.Verify
open private Scale.Inspect.cache Scale.Inspect.Cached.run Scale.Inspect.index
  from ZKVM.Proof.Universal.Scale.VerifyIndexed

variable (n id : Nat)

private def digest (s : Span) :=
  if id = 0 ∧ 3*n ≤ 2^32 ∧ s.length%8 = 0 then
    Proof.Seed.Octets.finish (Proof.Seed.Octets.start n) n s.packed []
  else publicHash.batch (3*n) (Merkle.frame (3*n) id (.leaf s.bits))

private theorem digest_eq (s : Span) :
    digest n id s = publicHash.batch (3*n) (Merkle.frame (3*n) id (.leaf s.bits)) := by
  unfold digest
  split
  · next ok =>
    rw [Proof.Seed.Octets.finish_eq n ok.2.1,Span.unpack s ok.2.2,List.append_nil,ok.1]
  · rfl

private def authenticate : {d : Nat} → Merkle.Index d → Path d → Bits
  | _, _, .leaf s => digest n id s
  | _, i, .next child sibling =>
    let x := authenticate (fun j => i j.succ) child
    publicHash.batch (3*n) (Merkle.frame (3*n) id (Merkle.join (i 0) x sibling.bits))

private theorem authenticate_eq {d : Nat} (i : Merkle.Index d) (p : Path d) :
    authenticate n id i p = Proof.Seed.Checking.walk publicHash (3*n) id i p.expand := by
  induction p with
  | leaf => exact digest_eq ..
  | next _ _ ih => rw [authenticate,Path.expand,Proof.Seed.Checking.walk,ih]

private def sibling (s : Span) (h : s.length = 3*n) (align : (3*n)%8 = 0) :
    Branch.Digest (3*n) :=
  ⟨s.packed, (Branch.toDigest s (h.symm ▸ align)).size.trans h⟩

private theorem sibling_eq (s : Span) (h : s.length = 3*n) (align : (3*n)%8 = 0) :
    (sibling n s h align).bits = s.bits := s.unpack (h.symm ▸ align)

private def ascent (p : Branch.Plan (3*n) id) (align : (3*n)%8 = 0) :
    {d : Nat} → Merkle.Index d → Path d → Option (Branch.Digest (3*n))
  | _, _, .leaf s =>
    some (Branch.leaf (3*n) id align s)
  | _, i, .next child other =>
    if h : other.length = 3*n then
      (ascent p align (fun j => i j.succ) child).map fun x =>
        let y := sibling n other h align
        if i 0 then p.hash y x else p.hash x y
    else none

private theorem ascent_eq (small : 3*n ≤ 512) (q : Branch.Plan (3*n) id) (align : (3*n)%8 = 0)
    {d : Nat} (i : Merkle.Index d) (p : Path d) (x : Branch.Digest (3*n))
    (ok : ascent n id q align i p = some x) :
    x.bits = authenticate n id i p := by
  induction p generalizing x with
  | leaf s =>
    rw [ascent,Option.some.injEq] at ok
    subst x
    rw [Branch.leaf_eq _ _ small,authenticate,digest_eq]
  | next child other ih =>
    rw [ascent] at ok
    split at ok
    · next h =>
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [authenticate,Merkle.join]
      split <;> rw [q.same,sibling_eq,ih _ y hy]
    · contradiction

private def readRoot {d : Nat} (i : Merkle.Index d) (p : Path d) :=
  if h : 3*n ≤ 512 ∧ (3*n)%8 = 0 then
    match ascent n id (Branch.plan (3*n) id h.1 h.2) h.2 i p with
    | some x => x.bits
    | none => authenticate n id i p
  else authenticate n id i p

private theorem readRoot_eq {d : Nat} (i : Merkle.Index d) (p : Path d) :
    readRoot n id i p = authenticate n id i p := by
  unfold readRoot
  split
  · next ok =>
    split
    · exact ascent_eq _ _ ok.1 _ _ _ _ _ ‹_›
    · rfl
  · rfl

variable (cs : List Proof.Protocol.Commit)

def check (p : Packet) : Bool :=
  match cs[p.query.position]? with
  | none => false
  | some c => readRoot n p.query.tree p.query.index p.path == c.root

theorem check_eq (p : Packet) :
    check n cs p = Proof.Seed.Checking.packet publicHash n cs p.expand := by
  simp only [check,Proof.Seed.Checking.packet,Packet.expand,readRoot_eq,authenticate_eq]
  rfl

abbrev Fetch := Proof.Proximity.Address → Option Span

private def index (ps : List Packet) :=
  ps.reverse.foldl (fun m p => m.insert (p.query.position,List.ofFn p.query.index) p.path.data)
    (∅ : Std.HashMap (Nat × Bits) Span)

structure Directory where
  lookup : Fetch

@[noinline] def directory (ps : List Packet) : Directory :=
  let db := index ps
  ⟨fun a => db[(a.position,List.ofFn a.index)]?⟩

def bits (get : Fetch) : Fri.Fetch := fun i => (get i).map Span.bits

theorem lookup_eq (ps : List Packet) :
    bits (directory ps).lookup =
      Scale.Inspect.Cached.run (Scale.Inspect.cache (ps.map Packet.expand)) := by
  funext a
  simp only [bits,directory,Scale.Inspect.cache]
  induction ps with
  | nil => rw [index,Scale.Inspect.index]; simp
  | cons p ps ih =>
    simp only [index,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.map_cons,Scale.Inspect.index,Std.HashMap.getElem?_insert,Packet.expand] at ih ⊢
    split
    · simp only [Option.map_some,Scale.Inspect.data,Path.data_eq]
    · exact ih

end Uxn.ZK.Transparent.Locate
