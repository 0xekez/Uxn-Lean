import ZKVM.Proof.Butterfly.Passes

/-! Transfer from two cosets and assemble both quotient pieces. -/
namespace Uxn.ZK.Proof.Batch
open Compute Proximity Domain Arithmetic Uxn.ZK.Proof.Stream

variable {I : Type} {e : Source I} {u : Env I} {d : I → Nat} {f : I → Binary}
  {s : (i : I) → Cube (f i) (d i)} {x y t : (i : I) → (f i).K}
  {a b : (i : I) → Additive.Table (f i).K (d i)}

def Stored (e : Source I) (f : I → Binary) {d : I → Nat}
    (a : (i : I) → Additive.Table (f i).K (d i)) :=
  Column e f (fun i => (a i).get)

namespace Stored

theorem pull {J : Type} {z : Source J} {g : J → I} (p : Stored e f a) (l : Link e z g) :
    Stored z (fun j => f (g j)) (fun j => a (g j)) := Column.pull p l

theorem build {v : (i : I) → VectorBits (d i) → (f i).K} (h : Column e f v) :
    Stored e f (fun i => Additive.Table.build (v i)) := by
  unfold Stored
  refine h.eq ?_
  intro i
  funext j
  rw [Additive.Table.get_build]

theorem transfer (p : Stored e f a) (params : Params e u) (ready : Ready u f)
    (space : Space u f s) (src : Value u f x) (dst : Value u f t) :
    Stored e f (fun i => Additive.transfer (s i) (x i) (t i) (a i)) :=
  Butterfly.compute params ready space src dst p

theorem extend (p : Stored e f a) (q : Stored e f b) (params : Params e u)
    (ready : Ready u f) (space : Space u f s)
    (src : Value u f x) (other : Value u f y) (dst : Value u f t) :
    Stored e f (fun i => Additive.extend (s i) (x i) (y i) (a i) (b i) (t i)) := by
  have low := p.transfer params ready space src dst
  have high := q.transfer params ready space other dst
  have z := ready.div (space.vanish ready (dst.sub src)) (space.vanish ready (other.sub src))
  simp only [Additive.extend]
  refine build (Column.combine low high params ?_)
  intro J c g j access _ l h
  exact l.add ((ready.pull access).mul (z.pull access) (h.sub l))

variable {v w : (i : I) → Additive.Data (f i) (d i)}

theorem ratio (params : Params e u) (ready : Ready u f) (space : Space u f s)
    (dst : Value u f t) (p : Stored e f (fun i => v i (t i)))
    (q : Stored e f (fun i => w i (t i))) :
    Stored e f (fun i => Additive.ratio (s i) (v i) (w i) (t i)) := by
  have z := space.vanish ready (dst.sub (Value.zero ready.width))
  simp only [Additive.ratio]
  refine build (Column.combine p q params ?_)
  intro J c g j access _ l h
  exact (ready.pull access).div (l.sub h) (z.pull access)

theorem quotient (params : Params e u) (ready : Ready u f) (space : Space u f s)
    (first : Value u f x) (second : Value u f y) (dst : Value u f t)
    (zero : Stored e f (fun i => v i 0)) (one : Stored e f (fun i => v i (x i)))
    (two : Stored e f (fun i => v i (y i))) (mask : Stored e f a) :
    Stored e f (fun i => (Additive.quotient (s i) (x i) (y i) (v i) (a i)).1 (t i)) ∧
    Stored e f (fun i => (Additive.quotient (s i) (x i) (y i) (v i) (a i)).2 (t i)) := by
  let low := fun i => Additive.extend (s i) 0 (x i) (v i 0) (a i)
  have extendLow {z : (i : I) → (f i).K} (hz : Value u f z) :=
    zero.extend mask params ready space (Value.zero ready.width) first hz
  have r := ratio (v := low) (w := v) params ready space first (extendLow first) one
  have s' := ratio (v := low) (w := v) params ready space second (extendLow second) two
  exact ⟨extendLow dst,r.extend s' params ready space first second dst⟩

end Stored
end Uxn.ZK.Proof.Batch
