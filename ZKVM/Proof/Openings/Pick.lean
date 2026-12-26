import ZKVM.Proof.Openings.Packets

/-! Opening a requested coordinate, with exactly the resize and
out-of-range behaviour of Address.pick. -/
namespace Uxn.ZK.Proof.Openings
open Compute Uxn.ZK.Proof.Stream Protocol Proximity RO.Merkle

theorem index_eq {h : Nat} (i : Index h) : (Serial.index h).put i = List.ofFn i := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.ofFn_succ]
    exact congrArg (i 0 :: ·) (ih (fun j => i j.succ))

variable {I : Type} {e : Source I} {n k h : I → Nat} {g : I → Oracle} {ls : I → List Layer}

theorem resize_index {x : (i : I) → Index (h i)} (dim : Counter e k)
    (size : Poly e.scale h) (bits : Stream.Produces e (fun i => List.ofFn (x i))) :
    Stream.Produces e (fun i => List.ofFn (resize (k i) (x i))) := by
  obtain ⟨_,p,d⟩ := dim.params
  obtain ⟨_,q,a,data⟩ := p.extend bits (by simpa using size)
  apply q.get
  refine ofFn (d.pull a) _ ?_
  intro J u f j access idx
  refine ((data.pull access).atBit idx).congr fun t => ?_
  by_cases lt : (j t).val < h (f t) <;> simp [resize,lt]

private theorem found (mode : Cost.Access) (b : Archive e n g ls)
    (q : I → Address) (idx : Counter e (fun i => (q i).position))
    (size : Poly e.scale (fun i => (q i).height))
    (bits : Stream.Produces e (fun i => List.ofFn (q i).index))
    (lt : ∀ i, (q i).position < (ls i).length) :
    Outputs e mode g ls (fun i => [q i]) := by
  let j := fun i => (⟨(q i).position,lt i⟩ : Fin (ls i).length)
  let layer := fun i => (ls i)[j i]
  let x := fun i => resize (layer i).height (q i).index
  let pick : (i : I) → Pick (ls i) := fun i => ⟨j i,x i⟩
  obtain ⟨label,rows⟩ := b.select j idx
  have data := resize_index rows.dim size bits
  have read := Traversal.reopen (l := layer) (t := x) mode b.width label rows data
    (fun i => b.stable i _ (List.getElem_mem _))
  have addr := ((idx.code.append label.code).append rows.dim.code).append data
  have out : Calls e mode g (fun i => series [Serial.packet.put (pick i).packet]) g := by
    refine read.map ?_
    intro J a f l path
    refine ((Stream.Produces.const _ (unary 1)).pair ((addr.pull l).append path)).congr fun i => ?_
    simp only [series,List.flatten_cons,List.flatten_nil,List.append_nil,Serial.packet,Pick.packet,
      index_eq,pick,layer,j,x]
    rfl
  refine out.congr (fun i => ?_) (fun _ => rfl)
  simp only [packets,List.filterMap_cons,Address.pick,dif_pos (lt i)]
  rfl

theorem pick (mode : Cost.Access) (b : Archive e n g ls)
    (q : I → Address) (idx : Counter e (fun i => (q i).position))
    (size : Poly e.scale (fun i => (q i).height))
    (bits : Stream.Produces e (fun i => List.ofFn (q i).index)) :
    Outputs e mode g ls (fun i => [q i]) := by
  apply Calls.cases (idx.lt b.count)
  · exact found mode (b.pull (Link.map _ Subtype.val)) (fun i => q i.val)
      (idx.on _) (size.map _) (bits.on _) (fun i => of_decide_eq_true i.property)
  · refine (Calls.pure (Stream.Produces.const _ (series [])) mode _).congr ?_ (fun _ => rfl)
    intro i
    simp [packets,Address.pick,of_decide_eq_false i.property]

end Uxn.ZK.Proof.Openings
