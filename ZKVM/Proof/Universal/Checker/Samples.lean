import ZKVM.Proof.Universal.Checker.Probe

/-! Check exactly four paths per security bit, regardless of height.
The first message can be malformed, so only its first field-width
bits are brought into the finite field computation. -/
namespace Uxn.ZK.Proof.Universal.Checker
open Geometry Proximity Protocol Compute Decoding Checking Uxn.ZK.Proof.Stream
open Arithmetic (Value)
open private Fri.shaped Fri.shaped_iff from ZKVM.Proof.Universal.Fri.Test

variable {I : Type} {u : Env I} {e : Source I} {n c h k l s : I → Nat}
    {m : I → Message} {ms : I → Prefix} {ps : I → List Packet}
    {v : (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i)}

theorem draw {d : I → Bits} (ph : Count u h) (reply : Computes u d)
    (t : (i : I) → Fin (4*n i)) (idx : Count u (fun i => (t i).val)) :
    Computes u (fun i => List.ofFn (FriSupport.draw (n i) 0 (h i+1) (d i) (t i))) := by
  have dim := ph.succ.add (Count.const u 3)
  refine Compute.ofFn dim _ ?_
  intro J w g j access pos
  refine ((reply.pull access).atBit (((dim.mul idx).pull access).add pos)).congr fun i => ?_
  simp only [FriSupport.draw,List.getElem?_toArray]

theorem take (f : Binary) (d : Bits) : f.read (d.take f.width) = Fri.read f d := by
  unfold Fri.read Binary.read
  apply congrArg f.encode
  funext j
  rw [List.getElem?_take,if_pos j.isLt]

theorem samples (q : Params e u) (pn : Count u n) (pc : Count u c) (ph : Count u h)
    (t : Local e u v) (first : Piece e u m) (rest : Messages e u ms)
    (len : ∀ i, (ms i).length = 3+(h i+1)) (data : Catalog u packet.view ps) :
    Flag e (fun i => (v i).plan.samples (m i) (ms i) (Fri.openings ((ps i).map Packet.answer))) := by
  simp only [Fri.Plan.samples]
  have size := (Arithmetic.field pc (Count.const _ 0) ph.succ.succ).width
  have out := first.data.take (q.counter size)
  obtain ⟨w,r,access,bits⟩ := q.extend out ((q.size size.bound).mono fun _ => List.length_take_le ..)
  have terminal : Value w (fun i => FieldAt (c i) (h i))
      (fun i => Fri.read (FieldAt (c i) (h i)) (m i).commit.data) :=
    (Value.read (size.pull access) bits).eq fun i => take (FieldAt (c i) (h i)) (m i).commit.data
  let test := fun i j => (v i).plan.probe (m i).commit (Fri.cached (FieldAt (c i) (h i)) (ms i)) ((ms i).drop (h i+1))
    (Fri.openings ((ps i).map Packet.answer)) (FriSupport.draw (n i) 0 (h i+1) (m i).reply j)
  refine r.all ((Count.const _ 4).mul (pn.pull access)) test ?_
  intro K d z g j link a key idx
  have fromU : Compute.Access u z g := access.trans key
  have addr := draw (n := fun i => n (g i)) (ph.pull fromU) (first.reply.pull fromU) j idx
  exact probe (v := fun i => v (g i)) (m := fun i => m (g i))
    (x := fun i => FriSupport.draw (n (g i)) 0 (h (g i)+1) (m (g i)).reply (j i))
    (ps := fun i => ps (g i)) (ms := fun i => ms (g i)) a (pc.pull fromU) (ph.pull fromU) (t.pull link fromU)
    (terminal.pull key) (rest.pull link fromU) (fun i => len (g i)) (data.pull fromU) addr

theorem shape (q : Params e u) (pn : Count u n) (ph : Count u h)
    (a : Messages e u ms) (len : ∀ i, (ms i).length = 3+(h i+1)) :
    Flag e (fun i => Fri.shaped (n i) 3 (h i+1) (ms i)) := by
  let j := fun i (t : Fin (h i+1)) => (⟨t.val,by rw [len]; have := t.isLt; omega⟩ : Fin (ms i).length)
  let test := fun i t => ((ms i).get (j i t)).commit.extra == FriSupport.foldExtra (n i) 0 (h i+1)
  have width := (ph.succ.add (Count.const u 3)).sub ((Count.const u 2).mul pn)
  refine (q.all ph.succ test ?_).congr fun i => ?_
  · intro J d w g t link r a₁ idx
    have piece := a.read g (fun i => j (g i) (t i)) link r a₁ idx
    exact r.get (sameCount piece.extra (width.pull a₁))
  · simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_finRange,forall_const,Fri.shaped_iff,Fri.Layout,
      len,true_and,test,beq_iff_eq]
    constructor
    · intro ok l lt
      let t : Fin (h i+1) := ⟨l,lt⟩
      exact ⟨_,List.getElem?_eq_getElem (j i t).isLt,ok t⟩
    · intro ok t
      obtain ⟨m,hit,val⟩ := ok t.val t.isLt
      have eq : (ms i).get (j i t) = m :=
        Option.some.inj ((List.getElem?_eq_getElem (j i t).isLt).symm.trans hit)
      rw [eq,val]

theorem test (q : Params e u) (pn : Count u n) (pc : Count u c) (ph : Count u h)
    (t : Local e u v) (first : Piece e u m) (rest : Messages e u ms)
    (len : ∀ i, (ms i).length = 3+(h i+1)) (data : Catalog u packet.view ps) :
    Flag e (fun i => (v i).plan.test (m i :: ms i) ((ps i).map Packet.answer)) := by
  have size := (ph.succ.add (Count.const u 3)).mul ((Count.const u 4).mul pn)
  have extra := sameCount first.extra (size.sub ((Count.const u 3).mul pn))
  have tags := Flag.binary (q.get extra) (shape q pn ph rest len) (· && ·)
  simp only [Fri.Plan.test,← Fri.openings_eq]
  exact Flag.binary tags (samples q pn pc ph t first rest len data) (· && ·)

end Uxn.ZK.Proof.Universal.Checker
