import ZKVM.Proof.Universal.Producer.Peripherals.Base
import ZKVM.Proof.Universal.Producer.Peripherals.Products

/-! Two post-challenge permutation accumulators share the same
challenge. The code here fixes the exact order of their four columns. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent
open Uxn.ZK.Proof.Domain (Known)
open Uxn.ZK.Proof.Sources (Header)

variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I} {c h k n : I → Nat}
    {x : I → PublicInput} {rs : I → List Sample} {p : Prepared h}
    {a : (i : I) → Scalar (c i) (h i)}

theorem getDigit {m t : I → Nat} (data : Digits u h m) (small : ∀ i, m i < 2^h i)
    (idx : Count u t) : Bit u (fun i => (m i).testBit (t i)) := by
  refine (data.atBit idx).congr fun i => ?_
  by_cases lt : t i < h i
  · simp [digits,Routing.bits,lt]
  · have bound := (small i).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt lt))
    simp [digits,lt,Nat.testBit_lt_two_pow bound]

theorem packed {f : I → Proximity.Binary} {v : I → Entry} (r : Ready u f)
    (short : ∀ i, (v i).2 < 2^h i)
    (data : Computes u (fun i => entry (h i) (v i))) :
    Value u f (fun i => MemoryPackets.encode (f i) (v i)) := by
  have acc := Fixed.get (x := fun i => (v i).1) accessRegister data.first
  have clk : Digits u h (fun i => (v i).2) := data.second
  refine Value.bits r.width ?_
  intro J z g j access idx
  let bit := fun i => decide ((j i).val < 33)
  have eq (i : J) : MemoryPackets.pack (v (g i)) =
      2^33 * (v (g i)).2 + MemoryPackets.pack ((v (g i)).1,0) := by
    simp only [MemoryPackets.pack,Nat.zero_add,Nat.zero_mul]
    omega
  have lt (i : J) : MemoryPackets.pack ((v (g i)).1,0) < 2^33 :=
    (MemoryPackets.pack_lt_iff _ 0).mpr (by simp)
  simp only [MemoryPackets.encode,Equiv.symm_apply_apply,eq,Nat.testBit_two_pow_mul_add _ (lt _)]
  apply Bit.cases (b := bit) (idx.lt (Count.const _ 33))
  · let yes := fun i => bit i = true
    have low (i : Subtype yes) : (j i.val).val < 33 := of_decide_eq_true i.property
    have index := finiteCount (idx.on yes) low
    refine (((acc.pull (access.on yes)).pair index).bit
      (fun p => (MemoryPackets.pack (p.1,0)).testBit p.2)).congr fun i => ?_
    simp only [if_pos (low i)]
  · let no := fun i => bit i = false
    have high (i : Subtype no) : ¬ (j i.val).val < 33 := of_decide_eq_false i.property
    refine (getDigit (clk.pull (access.on no)) (fun _ => short _)
      ((idx.sub (Count.const _ 33)).on no)).congr fun i => ?_
    simp only [if_neg (high i)]

theorem run (d : Grid e u c h) (z : Value u (F c h) a)
    (ok : ∀ i, (p i).Correct (x i) (rs i))
    (t : Fin 2) (tab : EntryTable e (fun i => (p i).events t)) :
    Batch.Matrix e (F c h) (fun i => ArgumentSlots.aux ((p i).accumulate (a i) t)) := by
  let v := fun i j => MemoryPackets.encode (F c h i) ((p i).events t j)
  have codes : Batch.Column e (F c h) (fun i x => v i (index x)) := by
    refine Batch.Table.map tab d.params ?_
    intro J w g r access _ data
    exact packed (d.ready.pull access) (v := fun i => (p (g i)).events t (index (r i)))
      (h := h ∘ g) (fun _ => Memory.Prepared.clocks _ (ok _) t _) data
  refine (products d z (v := v) codes).eq fun i => ?_
  rw [Memory.Prepared.accumulate,List.map_ofFn]
  rfl

theorem memoryAfter (d : Grid e u c h) (z : Value u (F c h) a)
    (ok : ∀ i, (p i).Correct (x i) (rs i))
    (source : EntryTable e (fun i => (p i).events 0))
    (current : EntryTable e (fun i => (p i).events 1)) :
    Batch.Matrix e (F c h) (fun i => (p i).after (a i)) := by
  have src := run d z ok 0 source
  have dst := run d z ok 1 current
  refine (Batch.Table.zip src dst).map d.params ?_
  intro J w g r access _ data
  have width := d.ready.width.pull access
  have left := Batch.known (Count.const w 2) data.first
  have right := Batch.known (Count.const w 2) data.second
  have a0 := Known.singleton (left.lookup width (fun _ => 0) (Count.const _ 0))
  have b0 := Known.singleton (right.lookup width (fun _ => 0) (Count.const _ 0))
  have a1 := Known.singleton (left.lookup width (fun _ => 1) (Count.const _ 1))
  have b1 := Known.singleton (right.lookup width (fun _ => 1) (Count.const _ 1))
  refine ((a0.append b0).append (a1.append b1)).data.congr fun i => ?_
  simp only [Batch.row_eq]
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl

theorem memory (d : Grid e u c h) (head : Header e n x) (cols : Count u k)
    {v : Cores c h k x} {s : Sources c h k} (inp : Input e u v s)
    (rom : ∀ i, (x i).rom.size ≤ 0xff00) (height : ∀ i, bootClockBits (x i) ≤ h i)
    (fits : ∀ i, Padding.Fits (x i) (rs i))
    (link : ∀ i, (v i).SuffixLinked (s i).rows (height i) (rs i)) :
    Assignment e u (fun i => Memory.witness (c i) (h i) (x i) (rs i)) := by
  let p := fun i => Memory.prepare (h i) (x i) (rs i)
  have ok : ∀ i, (p i).Correct (x i) (rs i) :=
    fun i => Memory.Prepared.correct (height i) (fits i)
  have slots := schedule d head cols inp rom height fits link
  have src := chronological (p := p) d.params (fillTime d.params d.height ok slots)
  have dst := ordered d.params d.height ok src
  refine ⟨memoryBefore d (p := p) slots src dst,?_⟩
  intro J b w g a l sub keys z
  exact memoryAfter (d.pull l sub keys) z (p := fun i => p (g i))
    (x := x ∘ g) (rs := rs ∘ g) (fun i => ok (g i)) (src.pull l) (dst.pull l)

end Uxn.ZK.Proof.Universal.Producer.Peripherals
