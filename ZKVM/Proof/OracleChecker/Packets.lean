import ZKVM.Proof.OracleChecker.Flags

/-! Check every packet in order, even after a failed comparison.
An absent commitment skips exactly that packet's oracle reads. -/
namespace Uxn.ZK.Proof.Checking
open Compiler Compute Decoding Uxn.ZK.Proof.Stream Protocol

variable {I : Type} {u : Env I} {e : Source I} {p : I → Packet} {n : I → Nat}
    {xs : I → List Raw} {ps : I → List Packet}

abbrev Checks (e : Source I) (g : I → Oracle) (out : I → Bool × Oracle) :=
  Calls e .readOnly g (fun i => [(out i).1]) (fun i => (out i).2)

theorem one (g : I → Oracle) (q : Params e u) (num : Counter e n)
    (cs : Catalog u raw.view xs) (label : I → Bits)
    (data : Computes u (fun i => packet.view (p i))) :
    Checks e g (fun i => (p i).check (n i) ((xs i).map (restore (label i))) (g i)) := by
  have a := opened data
  apply Calls.cases (q.get (a.position.lt cs.length))
  · let hit := fun i => decide ((p i).position < (xs i).length) = true
    have lt (i : Subtype hit) := of_decide_eq_true i.property
    let k := fun i : Subtype hit => ((xs i.val)[(p i.val).position]'(lt i)).2.2
    have r := cs.read Subtype.val (fun i : Subtype hit => ⟨_,lt i⟩)
      (Access.map _ _) (a.position.on _)
    have sub := q.pull (Link.map _ (Subtype.val (p := hit)))
    have root : Stream.Produces (e.on hit) k := sub.get r.second.second
    have h := authenticate (fun i => g i.val) sub ((Counter.const _ 3).mul (num.on hit)) (data.on hit)
    have work := h.map (y := fun i => [(RO.Merkle.walk (3*n i.val) (p i.val).tree
        (p i.val).index (p i.val).path (g i.val)).1 == k i]) (fun _ l x => x.equal (root.pull l))
    refine work.congr (fun i => ?_) (fun i => ?_) <;>
      simp only [Packet.check,List.getElem?_map,List.getElem?_eq_getElem (lt i),Option.map_some] <;> rfl
  · refine (Calls.pure (Stream.Produces.const _ [false]) .readOnly
      (g ∘ Subtype.val)).congr (fun i => ?_) (fun i => ?_) <;>
      simp only [Packet.check,List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false i.property)),Option.map_none] <;> rfl

theorem append (n : Nat) (cs : List Commit) (ps : List Packet) (p : Packet) (g : Oracle) :
    checkAll n cs (ps ++ [p]) g =
      let left := checkAll n cs ps g
      let right := p.check n cs left.2
      (left.1 && right.1,right.2) := by
  induction ps generalizing g with
  | nil =>
    change ((p.check n cs g).1 && true,(p.check n cs g).2) = (true && _,_)
    simp; rfl
  | cons q ps ih =>
    let a := q.check n cs g
    change (a.1 && (checkAll n cs (ps ++ [p]) a.2).1,(checkAll n cs (ps ++ [p]) a.2).2) = _
    rw [ih]
    dsimp only
    rw [← Bool.and_assoc]
    rfl

theorem packets (g : I → Oracle) (q : Params e u) (num : Counter e n)
    (cs : Catalog u raw.view xs) (label : I → Bits) (input : Catalog u packet.view ps) :
    Checks e g (fun i => checkAll (n i) ((xs i).map (restore (label i))) (ps i) (g i)) := by
  let rs := fun i => (xs i).map (restore (label i))
  let st := fun i t => checkAll (n i) (rs i) ((ps i).take t) (g i)
  have run : Checks e g (fun i => st i (ps i).length) := by
    refine Calls.iterate (q.counter input.length) (fun i t => [(st i t).1]) (fun i t => (st i t).2)
      (Stream.Produces.const _ [true]) ⟨_,Fits.const 1,fun _ _ _ => le_rfl⟩ ?_
    intro J d f t l idx lt prev
    obtain ⟨v,a,k,b⟩ := (q.pull l).more idx
    have origin := (Access.map u f).trans k
    have data := input.read f (fun i => ⟨_,lt i⟩) origin b
    have step := one (fun i => (st (f i) (t i)).2) a (num.pull l)
      (cs.pull origin) (fun i => label (f i)) data
    let next := fun i => ((ps (f i))[t i]'(lt i)).check (n (f i)) (rs (f i)) (st (f i) (t i)).2
    have work := step.map (y := fun i => [(st (f i) (t i)).1 && (next i).1])
      (fun _ h r => Flag.binary (prev.pull h) r (· && ·))
    refine work.congr (fun i => ?_) (fun i => ?_) <;>
      simp only [st,List.take_succ_eq_append_getElem (lt i),append] <;> rfl
  simpa only [st,List.take_length] using run

end Uxn.ZK.Proof.Checking
