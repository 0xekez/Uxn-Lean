import ZKVM.Proof.Universal.Checker.Samples

/-! Full receipt dispatch, including rejection of transcripts of the
wrong length and comparison with the whole public statement. -/
namespace Uxn.ZK.Proof.Universal
open Geometry Proximity Protocol Compute Decoding Checking Uxn.ZK.Proof.Stream Sources

namespace Checker
open private Fri.shaped_iff from ZKVM.Proof.Universal.Fri.Test

variable {I : Type} {u : Env I} {e : Source I} {n c h k l s : I → Nat}
    {label : I → Bits} {ms : I → Prefix} {ps : I → List Packet}
    {v : (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i)}

theorem correctLength (q : Params e u) (pn : Count u n) (pc : Count u c) (ph : Count u h)
    (t : Local e u v) (text : Stream.Produces e label) (log : Messages e u ms)
    (len : ∀ i, (ms i).length = 3+(h i+1)+1) (data : Catalog u packet.view ps) :
    Flag e (fun i => (v i).check (label i) (ms i) ((ps i).map Packet.answer)) := by
  have lt (i : I) : 3+(h i+1) < (ms i).length := by rw [len]; omega
  have old := log.atIndex q (fun i => ⟨_,lt i⟩) ((Count.const _ 3).add ph.succ)
  have bound : Flag e (fun i => ((ms i).getLast?.map (fun m => m.commit.data)) ==
      some (label i)) := by
    refine (old.data.equal text).congr fun i => ?_
    simp only [List.getLast?_eq_getElem?,len,Nat.add_sub_cancel,
      List.getElem?_eq_getElem (lt i),Option.map_some]
    rfl
  let head := fun i => (ms i).headD ⟨default,[]⟩
  let tail := fun i => (ms i).tail
  have eq : ms = fun i => head i :: tail i := by
    funext i
    have size := len i
    unfold head tail
    cases he : ms i with
    | nil => simp [he] at size
    | cons => rfl
  have split : Messages e u (fun i => head i :: tail i) := eq ▸ log
  obtain ⟨first,rest⟩ := split.split q
  have size : ∀ i, (tail i).length = 3+(h i+1) := fun i => by simp [tail,len]
  have ok : Flag e (fun i => (v i).plan.test (ms i) ((ps i).map Packet.answer)) :=
    (test q pn pc ph t first rest size data).congr fun i =>
      congrArg (fun w => [(v i).plan.test w ((ps i).map Packet.answer)]) (congrFun eq i).symm
  exact Flag.binary bound ok (· && ·)

theorem wrongLength {n c h k l s : Nat} (v : Circuit n c h k l s) (label : Bits)
    (ms : Prefix) (ps : List Answer) (bad : ms.length ≠ 3+(h+1)+1) :
    v.check label ms ps = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  cases ms with
  | nil => simp [Circuit.check,Protocol.pinned] at ok
  | cons head tail =>
    simp only [Circuit.check,Protocol.pinned,Fri.Plan.test,Bool.and_eq_true,Fri.shaped_iff] at ok
    exact bad (congrArg Nat.succ ok.2.1.2.1)

theorem verifier (q : Params e u) (pn : Count u n) (pc : Count u c) (ph : Count u h)
    (t : Local e u v) (text : Stream.Produces e label) (log : Messages e u ms)
    (data : Catalog u packet.view ps) :
    Flag e (fun i => (v i).check (label i) (ms i) ((ps i).map Packet.answer)) := by
  apply Flag.cases (q.get (log.length.eq ((Count.const _ 3).add ph.succ).succ))
  · let ok := fun i => decide ((ms i).length = 3+(h i+1)+1) = true
    have a := Compute.Access.map u (Subtype.val (p := ok))
    have r := Link.map e (Subtype.val (p := ok))
    exact correctLength (q.pull r) (pn.pull a) (pc.pull a) (ph.pull a) (t.pull r a)
      (text.pull r) (log.pull r a) (fun i => of_decide_eq_true i.property) (data.pull a)
  · exact (Stream.Produces.const _ [false]).congr fun i =>
      congrArg (fun b => [b]) (wrongLength _ _ _ _ (of_decide_eq_false i.property)).symm

end Checker

namespace Family
variable {W : Type} {front : Front W} (f : Family front)

def LocalTest := ∀ {I : Type} {e : Source I} {u : Env I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    Header e n x → Stream.Produces e (fun i => Code.bits (y i)) → Params e u →
    Count u n → Count u (fun i => (f.task (n i) (x i) (y i)).capacity) →
    Count u (fun i => (f.task (n i) (x i) (y i)).height) →
    Count u (fun i => (f.task (n i) (x i) (y i)).base) →
    Count u (fun i => (f.task (n i) (x i) (y i)).aux) →
    Count u (fun i => (f.task (n i) (x i) (y i)).slots) →
    Checker.Local e u (fun i => (f.task (n i) (x i) (y i)).circuit)

variable {f}

theorem computesTest (sim : Simulation) (shape : f.Shape) (t : f.LocalTest) :
    Checking.ComputesTest (f.argument sim).tests := by
  intro I e u n x y ms ps head out q log data
  obtain ⟨w,r,a,pn,pc,ph,pk,pl,ps'⟩ := shape.counts (y := y) head out q
  have checks : Checker.Local e w (fun i => (f.task (n i) (x i) (y i)).circuit) :=
    t (y := y) head out r pn pc ph pk pl ps'
  exact Checker.verifier r pn pc ph checks (head.label (y := y) out)
    (log.pull (Link.id _) a) (data.pull a)

theorem checker (sim : Simulation) (shape : f.Shape) (t : f.LocalTest) :
    ChecksBytes (f.argument sim) :=
  checkBytes sim shape (computesTest sim shape t)

end Family
end Uxn.ZK.Proof.Universal
