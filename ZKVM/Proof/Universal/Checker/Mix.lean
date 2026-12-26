import ZKVM.Proof.Universal.Checker.Rows

/-! Compile all independent matrix weights. The two quotient pieces
for each translation are ordered by their low bit, and the blinder
comes immediately after them. -/
namespace Uxn.ZK.Proof.Universal.Checker
open Proximity Geometry Protocol Compute Decoding Arithmetic
open Uxn.ZK.Proof.Domain (Known)

private theorem index {k s : Nat} (j : Fin s) (b : Bool) :
    (indexKey k s (.inr (j,b))).val = k+(j.val*2+b.toNat) := by
  cases b <;> simp [indexKey,finSumFinEquiv,finProdFinEquiv,finTwoEquiv,Nat.mul_comm,Nat.add_comm]

variable {I : Type} {u : Env I} {f : I → Binary} {c h k l s : I → Nat}
    {ps : I → List Packet} {x : (i : I) → Point (h i)} {d : I → Bits}

theorem coeff (w : Width u f) (bits : Computes u d)
    (j : (i : I) → Key (k i) (s i)) (idx : Count u (fun i => (indexKey _ _ (j i)).val)) :
    Value u f (fun i => weight (f i) (d i) (j i)) := by
  refine (Value.read w (bits.drop (w.mul idx))).eq fun i => ?_
  simp only [weight,Function.comp_apply,Interleave.weights,Binary.read,List.getElem?_toArray,
    List.getElem?_drop]

theorem linear (ready : Ready u f) (pk : Count u k) (_ : Count u s)
    {rows : (i : I) → Fin (k i) → (f i).K}
    (a : Known u f (fun i => List.ofFn (rows i))) (bits : Computes u d) :
    Value u f (fun i => ∑ j : Fin (k i),
      weight (k := k i) (s := s i) (f i) (d i) (.inl j) * rows i j) := by
  refine Value.sum ready.width pk _ ?_
  intro J w g j access idx
  have field := ready.pull access
  have z := coeff (k := fun i => k (g i)) (s := fun i => s (g i)) field.width
    (bits.pull access) (fun i => .inl (j i)) idx
  exact field.mul z ((a.pull access).lookup field.width j idx)

theorem split (ready : Ready u f) (pk : Count u k) (places : Count u s)
    {q : I → Bits} (proof : Computes u q) (bits : Computes u d) :
    Value u f (fun i => ∑ j : Fin (s i) × Bool,
      weight (k := k i) (s := s i) (f i) (d i) (.inr j) *
        Circuit.readAt (f i) (q i) (j.1.val*2+j.2.toNat)) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  refine Value.sum ready.width places _ ?_
  intro J w g j access idx
  have field := ready.pull access
  have term (b : Bool) : Value w (fun i => f (g i)) (fun i =>
      weight (k := k (g i)) (s := s (g i)) (f (g i)) (d (g i)) (.inr (j i,b)) *
        Circuit.readAt (f (g i)) (q (g i)) ((j i).val*2+b.toNat)) := by
    have pos := (idx.mul (Count.const w 2)).add (Count.const w b.toNat)
    have z := coeff (k := fun i => k (g i)) (s := fun i => s (g i)) field.width
      (bits.pull access) (fun i => .inr (j i,b)) (((pk.pull access).add pos).congr fun i =>
        by simp only [index])
    exact field.mul z (readAt field.width (proof.pull access) pos)
  exact (term true).add (term false)

theorem mix (pc : Count u c) (ph : Count u h) (pk : Count u k) (pl : Count u l)
    (places : Count u s) (data : Catalog u packet.view ps)
    (addr : Computes u (fun i => List.ofFn (x i))) {proof : I → Message}
    (bits : Computes u (fun i => (proof i).reply)) :
    Value u (fun i => FieldAt (c i) (h i))
      (fun i => mixed (c i) (h i) (k i) (l i) (s i) (payload (ps i)) (x i) (proof i)) := by
  have ready := Arithmetic.field pc (Count.const _ 0) ph.succ.succ
  have rows := rowData ready.width ph pk pl data addr
  have blob : Computes u (fun i => field (payload (ps i)) 0 (x i)) := (fetch ph data addr 0).tail
  have blind := readAt ready.width blob (places.mul (Count.const _ 2))
  have left := linear ready (pk.add pl) places rows bits
  have right := split ready (pk.add pl) places blob bits
  simp only [mixed,Fintype.sum_sum_type]
  exact blind.add (left.add right)

end Uxn.ZK.Proof.Universal.Checker
