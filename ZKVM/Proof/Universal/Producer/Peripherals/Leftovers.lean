import ZKVM.Proof.Universal.Producer.Peripherals.ArgumentOrder
import ZKVM.Proof.Universal.PublicData.Arguments

/-! The machine stores packet coordinates as d-bit numbers. A single
tag bit of state removes matched cells from the sorted stream. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument
open Compute Uxn.ZK.Proof.Stream Arguments AdjacentAir
open PublicData (key)
open Uxn.ZK.Proof.Sources (Header)
variable {I : Type} {e : Uxn.ZK.Proof.Stream.Source I} {u : Env I}
    {n d : I → Nat} {x : I → PublicInput} {ys : I → List Packet}

def code (d : Nat) (v : Item) := v.2 :: key d v.1

theorem key_len (d : Nat) (p : Packet) : (key d p).length = 2*d+10 := by
  rw [PublicData.key,List.length_ofFn,ArgumentSlots.width_eq]

theorem narrow (p : Params e u) (num : Count u d) (xs : I → List Packet) :
    Narrow e.toClock xs (fun i => key (d i)) :=
  ⟨_,((Poly.const 2).mul (p.size num.bound)).add (Poly.const 10),fun _ _ _ => (key_len ..).le⟩

theorem narrowCode (p : Params e u) (num : Count u d) (xs : I → List Item) :
    Narrow e.toClock xs (fun i => code (d i)) :=
  ⟨_,(((Poly.const 2).mul (p.size num.bound)).add (Poly.const 10)).add (Poly.const 1),
    fun _ _ _ => by simp only [code,List.length_cons,key_len,le_refl]⟩

theorem position (num : Count u d) {t : I → Nat} {v : I → Item}
    (idx : Count u t) (lt : ∀ i, t i < d i+d i) (off : ∀ i, (v i).1.offset < 2^d i)
    (data : Computes u (fun i => code (d i) (v i))) :
    Bit u (fun i => (address (d i) (v i)).testBit (t i)) := by
  simp only [code,PublicData.key_eq] at data
  have left : Digits u d (fun i => (v i).1.index) := by
    refine (data.tail.tail.take num).congr fun i => ?_
    simp only [List.tail_cons]
    rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
  have right : Digits u d (fun i => (v i).1.offset) := by
    refine ((data.tail.tail.drop num).take num).congr fun i => ?_
    simp only [List.tail_cons]
    rw [List.drop_append_of_le_length (by simp),List.drop_of_length_le (by simp),List.nil_append,
      List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
  let lo := fun i => decide (t i < d i)
  apply Bit.cases (b := lo) (idx.lt num)
  · let yes := fun i => lo i = true
    have low (i : Subtype yes) : t i.val < d i.val := of_decide_eq_true i.property
    refine ((right.on yes).lookup (fun i => ⟨_,low i⟩) (idx.on yes)).congr fun i => ?_
    simp only [address,rank,Nat.testBit_two_pow_mul_add _ (off _),if_pos (low i),Routing.bits]
  · let no := fun i => lo i = false
    have high (i : Subtype no) : ¬ t i.val < d i.val := of_decide_eq_false i.property
    let j := fun i : Subtype no => (⟨t i.val-d i.val,by have := lt i.val; omega⟩ : Fin (d i.val))
    refine ((left.on no).lookup j ((idx.sub num).on no)).congr fun i => ?_
    simp only [address,rank,Nat.testBit_two_pow_mul_add _ (off _),if_neg (high i),Routing.bits,j]

theorem tag (p : Params e u) (num : Count u d) (b : Bool)
    (data : Stream.Produces e (fun i => pack (ys i) (key (d i)))) :
    Stream.Produces e (fun i => pack ((ys i).map (fun a => (a,b))) (code (d i))) := by
  have go := Stream.Produces.transform (g := fun i a => b :: key (d i) a)
    p data (narrow p num ys) (fun _ _ _ _ bits => bits.cons b)
  exact go.congr fun _ => by simp only [pack,List.flatMap_map,code]

theorem sorted (p : Params e u) (head : Header e n x)
    (num : Count u (fun i => (x i).logSteps)) (sub : ∀ i, (ys i).Sublist (table (x i)))
    (actual : Stream.Produces e (fun i => pack (ys i) (key (x i).logSteps))) :
    Stream.Produces e (fun i => pack (Radix.order (address (x i).logSteps)
      (tagged (table (x i)) (ys i)) ((x i).logSteps+(x i).logSteps)) (code (x i).logSteps)) := by
  let xs := fun i => tagged (table (x i)) (ys i)
  have data : Stream.Produces e (fun i => pack (xs i) (code (x i).logSteps)) := by
    refine ((tag p num true actual).append
      (tag p num false (PublicData.packets_stream head))).congr ?_
    intro i
    simp only [xs,tagged,pack,List.flatMap_append]
  refine Radix.stream p (num.add num) data (narrowCode p num xs) ?_
  intro J a g t v access idx lt mem bits
  exact position (num.pull access) (v := v) idx lt
    (fun i => (bounds (tagged_mem (sub _) (mem i))).2) bits

theorem remove (p : Params e u) (num : Count u d) {xs : I → List Item}
    (data : Stream.Produces e (fun i => pack (xs i) (code (d i)))) :
    Stream.Produces e (fun i => pack (walk step false (xs i)).2 (key (d i))) := by
  let val := fun i j => [walk.state step false (xs i) j]
  let src := fun i j => code (d i) ((xs i).get j)
  let out := fun i => walk.emit step false (xs i) (fun a => Compiler.frame (key (d i) a))
  have input : Stream.Produces e (fun i => records (List.ofFn (src i))) := by
    refine data.congr fun i => ?_
    rw [show src i = code (d i) ∘ (xs i).get from rfl,← List.map_ofFn,List.ofFn_get]
    simp only [pack,records,List.flatMap_map]
  obtain ⟨_,size,le⟩ := narrowCode p num xs
  have work : Stream.Produces e (fun i => Compiler.pair (blocks (out i)) (val i (xs i).length)) := by
    refine Stream.Produces.pass p.data p.scale (Stream.Produces.const _ [false]) input
      (Stream.Produces.rows (xs := xs) (f := fun i => code (d i)) data)
      ⟨_,Poly.const 1,fun _ _ _ => le_rfl⟩
      ((size.map Sigma.fst).mono fun _ => le _ _ (List.get_mem ..)) ?_
    intro J a g j _ prev byte
    have old : Bit a (fun i => walk.state step false (xs (g i)) (j i).val) := prev
    have flag : Bit a (fun i => ((xs (g i)).get (j i)).2) := byte.head (·.getD false)
    have empty := old.binary flag (· || ·)
    refine ((empty.ite (Computes.const _ []) (framed byte.tail)).pair flag).congr fun i => ?_
    simp only [val,walk.next,out,walk.emit,step,src,code,List.tail_cons]
    split <;> simp
  exact work.first.congr fun i => walk.joined ..

theorem leftovers (head : Header e n x) (sub : ∀ i, (ys i).Sublist (table (x i)))
    (actual : Stream.Produces e (fun i => pack (ys i) (key (x i).logSteps))) :
    Stream.Produces e (fun i => pack (ArgumentSlots.leftover (table (x i)) (ys i))
      (key (x i).logSteps)) := by
  obtain ⟨u,p,num⟩ := head.log.params
  refine (remove p num (sorted p head num sub actual)).congr ?_
  intro i
  rw [sorted_leftover (sub i)]

end Uxn.ZK.Proof.Universal.Producer.Peripherals.Argument
