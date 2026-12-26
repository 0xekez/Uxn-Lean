import ZKVM.Proof.Universal.Scale.Issue
import ZKVM.Proof.Universal.Codec.Decode
import ZKVM.Proof.Universal.Scale.VerifyIndexed

/-! A verifier over packed receipts and an indexed oracle. The oracle
and arbitrary receipt are exactly the inputs of the specification.
Only a single path and a single sampled row need be expanded at a time. -/
namespace Uxn.ZK.Proof.Universal.Scale
open Protocol Codec
variable {S : Type} (db : Store S)
variable {n c h k l s : Nat} (v : Circuit n c h k l s)

def authenticate (label : Bits) (b : Bundle) : StateM S Bool := do
  let ms ← Inspect.messages db n b.commits
  let ok ← Inspect.checkAll db n b.commits b.packets
  return ok && Inspect.test v label ms b.packets

theorem authenticate_eq (label : Bits) (b : Bundle) :
    Same db (authenticate db v label b) (Protocol.verify n (v.check label) b.expand) := by
  unfold authenticate Protocol.verify Bundle.expand
  apply (Inspect.messages_eq db _ _).bind
  intro ms
  apply (Inspect.checkAll_eq db _ _ _).bind
  intro ok
  rw [Inspect.test_eq]
  exact result db _

/-- No circuit or opening is evaluated before the size and format checks. -/
def inspect (n : Nat) (x : PublicInput) (r : Receipt) (state : Paged.State) : Bool :=
  let h := Limits.depth n x
  let bound := Fri.Budget.bytes n h (uxn.F n x r.output).width (uxn.width n x r.output) 14 (h+1)
  decide (r.proofBytes.size ≤ bound) &&
    let label := Protocol.statement (x,r.output)
    match Codec.decode label r.proofBytes with
    | none => false
    | some b => (authenticate paged (uxn.circuit n x r.output) label b state).1

theorem inspect_correct (n : Nat) (x : PublicInput) (r : Receipt) (state : Paged.State) :
    inspect n x r state = (system execution uxn.argument).verify n x r state.oracle := by
  simp only [inspect,system,check,receive,← Codec.decode_eq]
  rw [Bool.and_comm]
  cases Codec.decode (Protocol.statement (x,r.output)) r.proofBytes with
  | none => rfl
  | some b =>
    have same := congrArg Prod.fst (authenticate_eq paged (uxn.circuit n x r.output)
      (Protocol.statement (x,r.output)) b state)
    exact congrArg (fun ok => ok && _) same

end Uxn.ZK.Proof.Universal.Scale
