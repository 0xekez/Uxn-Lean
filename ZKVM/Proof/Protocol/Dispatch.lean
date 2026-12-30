import ZKVM.Proof.Protocol.Clock
import ZKVM.Proof.Protocol.Verify

/-!
The oldest commitment is fixed before any of the challenges. An
invariant can be selected from its public data and its frozen rows.
The selection pays no union bound over the size of the family.
-/
namespace Uxn.ZK.Proof.Protocol
variable {n : Nat}

namespace Rule

def Chosen (select : Commit → Rows → Rule n) (xs : List Entry) :=
  ∀ e, xs.getLast? = some e → (select e.message.commit e.rows).safe xs

def dispatch (select : Commit → Rows → Rule n) : Rule n where
  safe := Chosen select
  init := by simp [Chosen]
  step xs c rows := by
    cases found : xs.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp found
      obtain ⟨bad,size,step⟩ := (select c rows).step [] c rows
      refine ⟨bad,size,fun d hd _ out e eq => ?_⟩
      obtain rfl := Option.some.inj eq
      exact step d hd (select c rows).init out
    | some first =>
      obtain ⟨bad,size,step⟩ := (select first.message.commit first.rows).step xs c rows
      refine ⟨bad,size,fun d hd ok out e eq => ?_⟩
      rw [List.getLast?_cons,found,Option.getD_some] at eq
      obtain rfl := Option.some.inj eq
      exact step d hd (ok _ found) out

def trivialRule (n : Nat) : Rule n where
  safe _ := True
  init := trivial
  step _ _ _ := ⟨[],Nat.zero_le _,fun _ _ _ _ => trivial⟩

end Rule

def pinned (label : Bits) (test : Test) (ms : Prefix) (as : List Answer) : Bool :=
  (ms.getLast?.map (fun m => m.commit.data)) == some label && test ms as

theorem pinned_iff {label : Bits} {test : Test} {xs : List Entry} {as : List Answer} :
    pinned label test (xs.map Entry.message) as = true ↔
      (∃ e, xs.getLast? = some e ∧ e.message.commit.data = label) ∧
      test (xs.map Entry.message) as = true := by
  simp [pinned,List.getLast?_map,Option.map_eq_some_iff]

abbrev Claim := PublicInput × PublicOutput

def statement (a : Claim) := Code.bits (a.1,Receipt.mk a.2 ByteArray.empty)

theorem statement_injective : Function.Injective statement := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ eq
  obtain ⟨rfl,h⟩ := Prod.mk.inj (claim_bits_injective eq)
  exact congrArg (Prod.mk x) (congrArg Receipt.output h)

end Uxn.ZK.Proof.Protocol
