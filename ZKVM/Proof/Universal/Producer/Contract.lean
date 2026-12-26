import ZKVM.Proof.Universal.Producer.Material

/-! Each commitment consumes a matrix stream. Later streams
are supplied on extensions of the machine source containing earlier
challenge replies. No transcript randomness is required by a row
procedure before it has been collected. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Geometry Proximity Arithmetic
open Uxn.ZK.Proof.Additive (board)
variable {I : Type} {n c h k l s : I → Nat}

abbrev Circuits (n c h k l s : I → Nat) :=
  (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i)

abbrev Witness (c h k l : I → Nat) :=
  (i : I) → Circuit.Witness (c i) (h i) (k i) (l i)

abbrev actual {n c h k l s : Nat} (v : Circuit n c h k l s)
    (w : Circuit.Witness c h k l) (r : Circuit.Randomness c h k l s) (a z : Scalar c h) :=
  materialize (v.gates a) z
    (together (prepare w.before r.base) (prepare (w.after a) r.aux)) r.quotient

structure Private (e : Source I) (u : Env I) (v : Circuits n c h k l s)
    (t : Witness c h k l) (r : Randomness c h k l s) : Prop where
  base : Batch.Matrix e (F c h) (fun i => board (prepare (t i).before (r i).base))
  aux : ∀ {J : Type} {b : Source J} {w : Env J} (g : J → I)
    (a : (i : J) → Scalar (c (g i)) (h (g i))),
    Link e b g → Params b w → Compute.Access u w g → Value w (F (c ∘ g) (h ∘ g)) a →
    Batch.Matrix b (F (c ∘ g) (h ∘ g))
      (fun i => board (prepare ((t (g i)).after (a i)) (r (g i)).aux))
  pieces : ∀ {J : Type} {b : Source J} {w : Env J} (g : J → I)
    (a z : (i : J) → Scalar (c (g i)) (h (g i))),
    Link e b g → Params b w → Compute.Access u w g → Value w (F (c ∘ g) (h ∘ g)) a →
    Value w (F (c ∘ g) (h ∘ g)) z →
    Batch.Matrix b (F (c ∘ g) (h ∘ g))
      (fun i => Circuit.pack (actual (v (g i)) (t (g i)) (r (g i)) (a i) (z i))
        (Circuit.blindWord (r (g i))))
  top : ∀ {J : Type} {b : Source J} {w : Env J} (g : J → I)
    (a z : (i : J) → Scalar (c (g i)) (h (g i))) (d : J → Bits),
    Link e b g → Params b w → Compute.Access u w g → Value w (F (c ∘ g) (h ∘ g)) a →
    Value w (F (c ∘ g) (h ∘ g)) z → Computes w d →
    Batch.Column b (F (c ∘ g) (h ∘ g))
      (fun i => Fri.buffer (Circuit.compressed
        (actual (v (g i)) (t (g i)) (r (g i)) (a i) (z i))
        (Circuit.blindWord (r (g i))) (d i)))

abbrev fake {n c h k l s : Nat} (v : Circuit n c h k l s)
    (r : Circuit.Randomness c h k l s) (a z : Scalar c h) (d : Bits) :=
  Privacy.draw v r (Privacy.blanks r) a z d

structure Public (e : Source I) (u : Env I) (v : Circuits n c h k l s)
    (r : Randomness c h k l s) (d : I → Bits) : Prop where
  base : Batch.Matrix e (F c h) (fun i => Privacy.first (Privacy.blanks (r i)))
  aux : Batch.Matrix e (F c h) (fun i => Privacy.second (Privacy.blanks (r i)))
  pieces : ∀ {J : Type} {b : Source J} {w : Env J} (g : J → I)
    (a z : (i : J) → Scalar (c (g i)) (h (g i))),
    Link e b g → Params b w → Compute.Access u w g → Value w (F (c ∘ g) (h ∘ g)) a →
    Value w (F (c ∘ g) (h ∘ g)) z →
    Batch.Matrix b (F (c ∘ g) (h ∘ g))
      (fun i =>
        let view := fake (v (g i)) (r (g i)) (a i) (z i) (d (g i))
        Circuit.pack view.columns view.mask)
  top : ∀ {J : Type} {b : Source J} {w : Env J} (g : J → I)
    (a z : (i : J) → Scalar (c (g i)) (h (g i))),
    Link e b g → Params b w → Compute.Access u w g → Value w (F (c ∘ g) (h ∘ g)) a →
    Value w (F (c ∘ g) (h ∘ g)) z →
    Batch.Column b (F (c ∘ g) (h ∘ g))
      (fun i => (fake (v (g i)) (r (g i)) (a i) (z i) (d (g i))).top)

variable {e : Source I} {u : Env I} {v : Circuits n c h k l s}
    {t : Witness c h k l} {r : Randomness c h k l s} {d : I → Bits}
    {J : Type} {a : Source J} {z : Env J} {f : J → I}

theorem Private.pull (p : Private e u v t r) (link : Link e a f)
    (access : Compute.Access u z f) :
    Private a z (fun j => v (f j)) (fun j => t (f j)) (fun j => r (f j)) where
  base := p.base.pull link
  aux g x l sub read := p.aux (f ∘ g) x (link.trans l) sub (access.trans read)
  pieces g x y l sub read := p.pieces (f ∘ g) x y (link.trans l) sub (access.trans read)
  top g x y bits l sub read := p.top (f ∘ g) x y bits (link.trans l) sub (access.trans read)

theorem Public.pull (p : Public e u v r d) (link : Link e a f)
    (access : Compute.Access u z f) :
    Public a z (fun j => v (f j)) (fun j => r (f j)) (d ∘ f) where
  base := p.base.pull link
  aux := p.aux.pull link
  pieces g x y l sub read := p.pieces (f ∘ g) x y (link.trans l) sub (access.trans read)
  top g x y l sub read := p.top (f ∘ g) x y (link.trans l) sub (access.trans read)

end Uxn.ZK.Proof.Universal.Producer
