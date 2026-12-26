import ZKVM.Proof.Universal.Producer.Tables
import ZKVM.Proof.Universal.Checker.Mix

/-! Matrix concatenation, fresh masking banks and interleaved proof
columns. These transformations operate on streams of bounded rows. -/
namespace Uxn.ZK.Proof
open Compute Uxn.ZK.Proof.Stream Arithmetic

namespace Universal.Producer
open Geometry
open Uxn.ZK.Proof.Domain (Known)
variable {I : Type} {e : Source I} {u : Env I} {c h k l s : I → Nat}

theorem Material.masks {m : Randomness c h k l s} (data : Material e u c h k l s m)
    (d : Grid e u c h) (num : Count u k) :
    Bank e u c h (fun i => Fin.append (m i).base (m i).aux) := by
  intro J a z f j link sub keys idx
  have q := d.pull link sub keys
  refine ⟨sub.counter q.height,⟨_,sub.size q.ready.width.bound,
    fun _ _ => (Proximity.Binary.write_length ..).le⟩,?_⟩
  let lt := fun i => decide ((j i).val < k (f i))
  apply Flag.cases (b := lt) (sub.get (idx.lt (num.pull keys)))
  · let yes := fun i => lt i = true
    have hit (i : Subtype yes) : (j i.val).val < k (f i.val) := of_decide_eq_true i.property
    have table := data.base _ (fun i => ⟨_,hit i⟩) (link.on yes)
      (sub.pull (Link.map _ Subtype.val)) (keys.on yes) (idx.on yes)
    refine table.data.congr fun i => ?_
    dsimp only
    conv_rhs => rw [show j i.val = Fin.castAdd (l (f i.val)) ⟨_,hit i⟩ from rfl,Fin.append_left]
  · let no := fun i => lt i = false
    have miss (i : Subtype no) : k (f i.val) ≤ (j i.val).val :=
      Nat.le_of_not_gt (of_decide_eq_false i.property)
    let ix (i : Subtype no) : Fin (l (f i.val)) :=
      ⟨(j i.val).val-k (f i.val),by have := miss i; have bound := (j i.val).isLt; dsimp only at bound; omega⟩
    have table := data.aux _ ix (link.on no) (sub.pull (Link.map _ Subtype.val)) (keys.on no)
      ((idx.sub (num.pull keys)).on no)
    refine table.data.congr fun i => ?_
    have point : j i.val = Fin.natAdd (k (f i.val)) (ix i) :=
      Fin.ext (by simp [ix]; have := miss i; omega)
    dsimp only
    rw [point,Fin.append_right]

abbrev Words (c h k s : I → Nat) :=
  (i : I) → Circuit.Words (c i) (h i) (k i) (s i)

structure Columns (e : Source I) (c h k s : I → Nat) (v : Words c h k s) : Prop where
  base : Batch.Matrix e (F c h) (fun i j => v i (.inl j))
  part : ∀ b, Batch.Matrix e (F c h) (fun i j => v i (.inr (j,b)))

variable {v : Words c h k s} {m : (i : I) → Point (h i) → Scalar (c i) (h i)}

theorem Columns.pack (q : Columns e c h k s v) (d : Grid e u c h)
    (ps : Count u s) (blind : Batch.Column e (F c h) m) :
    Batch.Matrix e (F c h) (fun i => Circuit.pack (v i) (m i)) := by
  refine (Batch.Table.zip (Batch.Table.zip (q.part false) (q.part true)) blind).map d.params ?_
  intro J a g x access addr cells
  let w := d.ready.width.pull access
  have num := ps.pull access
  have low := Batch.known num cells.first.first
  have high := Batch.known num cells.first.second
  have mask : Value a (F (c ∘ g) (h ∘ g)) (fun i => m (g i) (x i)) := cells.second
  simp only [Batch.row_eq]
  refine (Known.ofFn w (num.mul (Count.const _ 2)).succ _ ?_).data
  intro K b f j read idx
  let lt := fun i => decide ((j i).val < s (g (f i))*2)
  apply Bit.cases (b := lt) (idx.lt ((num.pull read).mul (Count.const _ 2)))
  · let yes := fun i => lt i = true
    have hit (i : Subtype yes) : (j i.val).val < s (g (f i.val))*2 := of_decide_eq_true i.property
    let ix (i : Subtype yes) : Fin (s (g (f i.val))) :=
      ⟨(j i.val).val/2,by have := hit i; omega⟩
    have r := read.on yes
    have small := (w.pull r)
    have p := (low.pull r).lookup small ix (idx.half.on yes)
    have t := (high.pull r).lookup small ix (idx.half.on yes)
    have bit := (idx.testBit (Count.const _ 0)).on yes
    refine (Value.select bit t p).eq fun i => ?_
    dsimp only
    rw [Circuit.pack,dif_pos (hit i)]
    by_cases odd : (j i.val).val%2 = 1 <;> simp [Nat.testBit_eq_decide_div_mod_eq,odd,ix]
  · let no := fun i => lt i = false
    have miss (i : Subtype no) : ¬ (j i.val).val < s (g (f i.val))*2 :=
      of_decide_eq_false i.property
    refine (mask.pull (read.on no)).eq fun i => ?_
    dsimp only
    rw [Circuit.pack,dif_neg (miss i)]

open private index from ZKVM.Proof.Universal.Checker.Mix in
theorem Columns.weighted (q : Columns e c h k s v) (p : Grid e u c h)
    (pk : Count u k) (ps : Count u s) {d : I → Bits} (bits : Computes u d) :
    Batch.Column e (F c h) (fun i x => ∑ j, weight (F c h i) (d i) j * v i j x) := by
  refine (Batch.Table.zip q.base (Batch.Table.zip (q.part true) (q.part false))).map p.params ?_
  intro J a f x access _ data
  have ready := p.ready.pull access
  have m := pk.pull access
  have t := ps.pull access
  have left := Checker.linear ready m t (Batch.known m data.first) (bits.pull access)
  have part (b : Bool) (cell : Known a (fun i => F c h (f i))
      (fun i => List.ofFn (fun j => v (f i) (.inr (j,b)) (x i)))) :
      Value a (fun i => F c h (f i)) (fun i =>
        ∑ j : Fin (s (f i)), weight (k := k (f i)) (F c h (f i)) (d (f i)) (.inr (j,b)) *
          v (f i) (.inr (j,b)) (x i)) := by
    refine Value.sum ready.width t _ ?_
    intro K w g j read idx
    have field := ready.pull read
    have pos := (idx.mul (Count.const w 2)).add (Count.const w b.toNat)
    have z := Checker.coeff (k := fun i => k (f (g i))) (s := fun i => s (f (g i))) field.width
      (bits.pull (access.trans read)) (fun i => .inr (j i,b))
      (((m.pull read).add pos).congr fun i => by simp only [index])
    exact field.mul z ((cell.pull read).lookup field.width j idx)
  have a1 := part true (Batch.known t data.second.first)
  have a0 := part false (Batch.known t data.second.second)
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
  exact left.add (a1.add a0)

end Universal.Producer
end Uxn.ZK.Proof
