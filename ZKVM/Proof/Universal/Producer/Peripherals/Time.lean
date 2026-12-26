import ZKVM.Proof.Universal.Producer.Peripherals.Boot

/-! Resolve idle transactions by carrying exactly the most recent
byte written to address zero through the scheduled slots. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent
open Uxn.ZK.Proof.Sources (Header)

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h k n : I → Nat}
    {x : I → PublicInput} {v : Cores c h k x} {s : Sources c h k}
    {rs : I → List Sample}

abbrev SlotTable (e : Uxn.ZK.Proof.Stream.Source I) {h : I → Nat} (p : Prepared h) :=
  Batch.Table e (fun i x => slotRegister.put ((p i).slots (index x)))

theorem schedule (d : Grid e u c h) (head : Header e n x) (cols : Count u k)
    (inp : Input e u v s) (rom : ∀ i, (x i).rom.size ≤ 0xff00)
    (height : ∀ i, bootClockBits (x i) ≤ h i) (fits : ∀ i, Padding.Fits (x i) (rs i))
    (link : ∀ i, (v i).SuffixLinked (s i).rows (height i) (rs i)) :
    SlotTable e (fun i => Memory.prepare (h i) (x i) (rs i)) := by
  obtain ⟨a,p,l,log⟩ := d.params.extend head.log.read (by simpa using head.log.poly)
  have initial := bootTable d head rom height
  refine (Batch.Table.zip initial inp.rows).map p ?_
  intro J z g r access addr data
  have keys := l.trans access
  let j := fun i => index (r i)
  have bits : Computes z (fun i => List.ofFn (row _ (j i))) :=
    addr.congr fun i => congrArg List.ofFn (row_index (r i)).symm
  let run := fun i => decide (Padding.base (x (g i)) (h (g i)) ≤ (j i).val)
  apply Bit.cases (b := run) (active (x := x ∘ g) (d.height.pull keys) (log.pull access) j bits)
  · let yes := fun i => run i = true
    have ge (i : Subtype yes) : Padding.base (x (g i.val)) (h (g i.val)) ≤ (j i.val).val :=
      of_decide_eq_true i.property
    have readRow := Batch.known (cols.pull keys) data.second
    have rowPort := inp.ports.slot g (fun i => read (s (g i)).rows (j i)) keys
      (readRow.eq (fun i => congrArg (fun a => List.ofFn (fun t => (s (g i)).rows t a))
        (row_index (r i)).symm))
    apply slotRead (d.ready.pull (keys.on yes))
    refine (rowPort.pull (Compute.Access.map z (fun i : Subtype yes => i.val))).eq ?_
    intro i
    dsimp only
    rw [suffixSlot _ (height _) (fits _) _ (link _) _ (ge i)]
    rfl
  · let no := fun i => run i = false
    refine (data.first.on no).congr fun i => ?_
    have lt : (j i.val).val < Padding.base (x (g i.val)) (h (g i.val)) :=
      Nat.lt_of_not_ge (of_decide_eq_false i.property)
    change slotRegister.put ((boot (x (g i.val)))[(j i.val).val]?) = _
    simp only [Memory.prepare,Memory.load,List.getElem?_toArray]
    rw [Padding.prefix_at _ (height _) _ lt]
    rfl

private def byteRegister : Register Byte where
  put x := Register.byte.put (UInt8.ofBitVec x)
  width := 8
  short _ := Register.byte.short _
  inj _ _ eq := congrArg UInt8.toBitVec (Register.byte.inj eq)

private def fillStep (b : Byte) : Option Universal.Access → Byte × List Universal.Access
  | none => (b,[Padding.idle b])
  | some a => (if a.addr = Loc.ram 0 then a.new else b,[a])

private theorem fillStep_eq (b : Byte) (xs : List (Option Universal.Access)) :
    (walk fillStep b xs).2 = Padding.fill b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [walk,fillStep,List.cons_append,List.nil_append,ih,Padding.fill]
    rfl

theorem fillTime {p : Prepared h} (params : Params e u) (height : Count u h)
    (ok : ∀ i, (p i).Correct (x i) (rs i)) (slots : SlotTable e p) :
    Batch.Table e (fun i x => accessRegister.put ((p i).time (index x))) := by
  let xs := fun i => List.ofFn (p i).slots
  have data : Stream.Produces e (fun i => pack (xs i) slotRegister.put) := by
    refine (asStream (w := fun i j => slotRegister.put ((p i).slots j)) slots).congr fun i => ?_
    simp only [records,xs,pack,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have work := walking (s := fun _ => 0) byteRegister slotRegister fillStep
    (fun a => Compiler.frame (accessRegister.put a)) (Stream.Produces.const _ _) data
  refine asTable (w := fun i j => accessRegister.put ((p i).time j)) params height
    ⟨_,Poly.const accessRegister.width,fun _ _ => accessRegister.short _⟩ ?_
  refine work.first.congr fun i => ?_
  rw [fillStep_eq,show xs i = _ from (ok i).slots,← Padding.events,← (ok i).time]
  simp only [records,List.flatMap_def,List.map_ofFn,Function.comp_def]

end Uxn.ZK.Proof.Universal.Producer.Peripherals
