import ZKVM.Proof.Universal.Scale.Oracle
import ZKVM.Proof.Universal.Scale.VerifySample

/-! The address index stores payload providers. Reverse insertion
preserves first match even for malformed or repeated queries. -/
namespace Uxn.ZK.Proof.Universal.Scale.Inspect
open Protocol Proximity Codec

def data (p : Pkt) (_ : Unit) := (p.path ()).data

open private Fri.shaped from ZKVM.Proof.Universal.Fri.Test

private def index (ps : List Pkt) :=
  ps.reverse.foldl (fun m p => m.insert (p.query.position,List.ofFn p.query.index) (data p))
    (∅ : Std.HashMap (Nat × Bits) (Unit → Bits))

/-- Keep the completed index outside the query loop. A partially
applied function can be eta-expanded into a fresh index per lookup. -/
private structure Cached where
  run : Fri.Fetch

@[noinline] private def cache (ps : List Pkt) : Cached :=
  let db := index ps
  ⟨fun a => db[(a.position,List.ofFn a.index)]?.map (· ())⟩

private theorem fetch_eq (ps : List Pkt) :
    (cache ps).run = Fri.byIndex ((ps.map Pkt.expand).map Packet.answer) := by
  rw [← Fri.openings_eq]
  funext a
  simp only [cache,Fri.openings,lookup]
  induction ps with
  | nil => rw [index,List.reverse_nil,List.foldl_nil,Std.HashMap.getElem?_empty]; rfl
  | cons x xs ih =>
    rw [index,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Std.HashMap.getElem?_insert,List.map_cons,List.map_cons,List.find?_cons]
    have same : ((x.query.position,List.ofFn x.query.index) == (a.position,List.ofFn a.index)) =
        requestAt a.position a.index x.expand.answer := rfl
    rw [same]
    cases requestAt a.position a.index x.expand.answer
    · exact ih
    · rfl

variable {n c h k l s : Nat} (v : Circuit n c h k l s)

def test (label : Bits) (ms : Prefix) (ps : List Pkt) : Bool :=
  (ms.getLast?.map (fun m => m.commit.data)) == some label &&
    match ms with
    | [] => false
    | m::tail => m.commit.extra == FriSupport.extra n 0 (h+1) && Fri.shaped n 3 (h+1) tail &&
        samples v m tail ((cache ps).run)

theorem test_eq (label : Bits) (ms : Prefix) (ps : List Pkt) :
    test v label ms ps = v.check label ms ((ps.map Pkt.expand).map Packet.answer) := by
  cases ms <;> simp only [test,samples_eq,fetch_eq,Circuit.check,pinned,Fri.Plan.test]

end Uxn.ZK.Proof.Universal.Scale.Inspect
