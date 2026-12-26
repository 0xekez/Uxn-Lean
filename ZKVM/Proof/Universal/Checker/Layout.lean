import ZKVM.Proof.Universal.Checker.Mix

/-!
The layout must supply only its translations and the batched residual
at an arbitrary point. It may stream public inputs for both operations.
Both row arguments contain exactly k + l decoded field elements.
-/
namespace Uxn.ZK.Proof.Universal.Checker
open Proximity Geometry Protocol Compute Decoding Arithmetic Uxn.ZK.Proof.Stream
open Uxn.ZK.Proof.Domain (Known)

variable {I J : Type} {n c h k l s : I → Nat}

structure Layout (e : Source I) (u : Env I)
    (v : (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i)) : Prop where
  slot : ∀ {J : Type} {d : Source J} {w : Env J} (g : J → I) (j : (i : J) → Fin (s (g i))),
    Link e d g → Params d w → Compute.Access u w g → Count w (fun i => (j i).val) →
    Stream.Produces d (fun i => List.ofFn ((v (g i)).slots (j i)))
  gates : ∀ {J : Type} {d : Source J} {w : Env J} (g : J → I) (j : (i : J) → Fin (s (g i)))
    (a z x : (i : J) → Scalar (c (g i)) (h (g i)))
    (left right : (i : J) → Fin (k (g i)+l (g i)) → Scalar (c (g i)) (h (g i))),
    Link e d g → Params d w → Compute.Access u w g → Count w (fun i => (j i).val) →
    Value w (fun i => FieldAt (c (g i)) (h (g i))) a →
    Value w (fun i => FieldAt (c (g i)) (h (g i))) z →
    Value w (fun i => FieldAt (c (g i)) (h (g i))) x →
    Known w (fun i => FieldAt (c (g i)) (h (g i))) (fun i => List.ofFn (left i)) →
    Known w (fun i => FieldAt (c (g i)) (h (g i))) (fun i => List.ofFn (right i)) →
    Stream.Produces d (fun i => (FieldAt (c (g i)) (h (g i))).write
      (fold (z i) (((v (g i)).gates (a i)).run (j i) (x i) (left i) (right i))))

variable {e : Source I} {u : Env I}
    {v : (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i)}

theorem Layout.pull {d : Source J} {w : Env J} {g : J → I}
    (p : Layout e u v) (link : Link e d g) (access : Compute.Access u w g) :
    Layout d w (fun i => v (g i)) where
  slot f j l q k := p.slot (g ∘ f) j (link.trans l) q (access.trans k)
  gates f j a z x left right l q k :=
    p.gates (g ∘ f) j a z x left right (link.trans l) q (access.trans k)

variable {f : I → Binary} {a b : (i : I) → (f i).K}

theorem compare (left : Stream.Produces e (fun i => (f i).write (a i)))
    (right : Stream.Produces e (fun i => (f i).write (b i))) :
    Flag e (fun i => decide (a i = b i)) := by
  refine (left.equal right).congr fun i => ?_
  simp only [List.cons.injEq,and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  exact (Function.LeftInverse.injective (show Function.LeftInverse (f i).read (f i).write
    from (f i).read_write)).eq_iff

variable {ps : I → List Packet} {x : (i : I) → Point (h i)} {base aux : I → Message}

theorem equation (q : Params e u) (pc : Count u c) (ph : Count u h) (pk : Count u k)
    (pl : Count u l) (p : Layout e u v) (data : Catalog u packet.view ps)
    (addr : Computes u (fun i => List.ofFn (x i))) (j : (i : I) → Fin (s i))
    (idx : Count u (fun i => (j i).val))
    (other : Computes u (fun i => List.ofFn ((grid (c i) (v i).slots).shift (j i) (x i))))
    (baseBits : Computes u (fun i => (base i).reply)) (auxBits : Computes u (fun i => (aux i).reply)) :
    Flag e (fun i => gate (v i) (payload (ps i)) (x i) (base i) (aux i) (j i)) := by
  have ready := Arithmetic.field pc (Count.const _ 0) ph.succ.succ
  have t := (Uxn.ZK.Proof.Domain.domain pc (Count.const _ 0) ph.succ).point ready.width addr
  have sub := Uxn.ZK.Proof.Domain.subspace pc (Count.const _ 0) ph.succ
  have offset := Uxn.ZK.Proof.Domain.outside pc (Count.const _ 0) ph.succ
  have zero := sub.vanish ready (t.sub offset)
  have split := sub.vanish ready (t.sub ready.zero)
  have out : Computes u (fun i => field (payload (ps i)) 0 (x i)) := (fetch ph data addr 0).tail
  have low := readAt ready.width out (idx.mul (Count.const u 2))
  have high := readAt ready.width out (idx.mul (Count.const u 2)).succ
  have rhs := ready.mul zero (low.sub (ready.mul split high))
  have left := rowData ready.width ph pk pl data addr
  have right := join ready.width pk pl (Computes.const _ []) (fetch ph data other 1).tail
  have lhs := p.gates id j _ _ _ _ _ (Link.id _) q (Compute.Access.id _) idx
    (Value.read ready.width baseBits) (Value.read ready.width auxBits) t left right
  exact compare lhs (q.get rhs)

end Uxn.ZK.Proof.Universal.Checker
