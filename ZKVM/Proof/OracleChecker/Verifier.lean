import ZKVM.Proof.OracleChecker.Messages

/-! The last machine obligation is deterministic. It receives public
fields, the exact replayed messages and random access to authenticated
packets. No honesty assumption is available, even on this branch. -/
namespace Uxn.ZK.Proof.Checking
open Compiler Compute Decoding Uxn.ZK.Proof.Stream Protocol Sources

def runOn (tests : Tests) (n : Nat) (x : PublicInput) (r : Receipt) : RO.Read Bool :=
  match Serial.decode (statement (x,r.output)) r.proofBytes with
  | none => pure false
  | some t => Protocol.verify n (tests n x r.output) t

def ComputesTest (tests : Tests) := ∀ {I : Type} {e : Source I} {u : Env I}
    {n : I → Nat} {x : I → PublicInput} {y : I → PublicOutput}
    {ms : I → Prefix} {ps : I → List Packet},
    Header e n x → Stream.Produces e (fun i => Code.bits (y i)) → Params e u →
    Messages e u ms → Catalog u packet.view ps →
    Flag e (fun i => tests (n i) (x i) (y i) (ms i) ((ps i).map Packet.answer))

variable {tests : Tests} {I : Type} {e : Source I} {u : Env I}
    {n : I → Nat} {x : I → PublicInput} {y : I → PublicOutput}

theorem structured (test : ComputesTest tests) (g : I → Oracle) (a : Header e n x)
    (out : Stream.Produces e (fun i => Code.bits (y i))) (q : Params e u)
    {r : I → ReceiptData} (cs : Catalog u raw.view (fun i => (r i).1))
    (ps : Catalog u packet.view (fun i => (r i).2)) :
    Checks e g (fun i => Protocol.verify (n i) (tests (n i) (x i) (y i))
      (expand (statement (x i,y i)) (r i)) (g i)) := by
  let label := fun i => statement (x i,y i)
  let run := fun i => play (n i) (label i) (r i).1 (g i)
  have l := a.label (y := y) out
  obtain ⟨z,sub,b,count⟩ := q.more a.security
  have size := sub.size (local_replies g count label (cs.pull b))
  refine (challenges g q a.security l cs).bind ?_
  intro J d f link log
  obtain ⟨v,p,k,data⟩ := (q.pull link).extend log (size.comp f link.scale)
  have origin := (Access.map u f).trans k
  have ms := messages (ms := fun j => (run (f j)).1) (l.pull link) (cs.pull origin)
    (fun _ => replay_commits ..) data
  have checked := test (y := fun i => y (f i)) (a.pull link) (out.pull link)
    p ms (ps.pull origin)
  refine (packets (fun j => (run (f j)).2) p (a.security.pull link)
    (cs.pull origin) (label ∘ f) (ps.pull origin)).map ?_
  intro K s v h ok
  exact Flag.binary ok (checked.pull h) (· && ·)

theorem checkBytes (test : ComputesTest tests) (g : I → Oracle) (a : Header e n x)
    (out : Stream.Produces e (fun i => Code.bits (y i))) (q : Params e u)
    {b : I → ByteArray} (input : Computes u (fun i => Code.bits (b i))) :
    Checks e g (fun i => runOn tests (n i) (x i) ⟨y i,b i⟩ (g i)) := by
  have ok := Decoding.check q (a.label (y := y) out) input
  apply Calls.cases ok
  · let yes := fun i => canonical (statement (x i,y i)) (b i) = true
    have h := Link.map e (Subtype.val (p := yes))
    obtain ⟨cs,ps⟩ := Decoding.parsed (b := fun i : Subtype yes => b i.val) (input.on yes)
    have verified := structured test (g ∘ Subtype.val) (a.pull h) (y := y ∘ Subtype.val)
      (out.pull h) (q.pull h) (r := fun i => parse (b i.val)) cs ps
    refine verified.congr (fun i => ?_) (fun i => ?_) <;>
      simp only [runOn,Decoding.decoded] <;> rw [if_pos i.property] <;> rfl
  · refine (Calls.pure (Stream.Produces.const _ [false]) .readOnly (g ∘ Subtype.val)).congr
      (fun i => ?_) (fun i => ?_) <;>
      simp only [runOn,Decoding.decoded] <;> rw [if_neg (Bool.eq_false_iff.mp i.property)] <;> rfl

end Uxn.ZK.Proof.Checking
