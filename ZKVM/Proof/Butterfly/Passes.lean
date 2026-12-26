import ZKVM.Proof.Butterfly.Column

/-! A machine for additive transfer using a single table-length factor. -/
namespace Uxn.ZK.Proof.Butterfly
open Proximity Compute Arithmetic Domain Uxn.ZK.Proof.Stream Batch
variable {I : Type} {e : Source I} {u : Env I} {d r : I → Nat} {f : I → Binary}
  {s : (i : I) → Cube (f i) (d i)} {c t : (i : I) → (f i).K}
  {v : (i : I) → VectorBits (d i) → (f i).K}

theorem pass (dir : Bool) (params : Params e u) (ready : Ready u f)
    (space : Space u f s) (base : Value u f c) (idx : Count u r)
    (lt : ∀ i, r i < d i) (p : Column e f v) :
    Column e f (fun i => step dir (s i) (c i) (r i) (v i)) := by
  have q := p.shift params (direction space.dim idx)
  refine p.combine q params ?_
  intro J a g x access addr first other
  exact evaluate (v := fun j => v (g j)) dir (ready.pull access) (space.pull access)
    (base.pull access) (idx.pull access) (fun j => lt (g j)) addr first other

theorem forward (params : Params e u) (ready : Ready u f)
    (space : Space u f s) (base : Value u f c) (p : Column e f v) :
    Column e f (fun i => down (s i) (c i) (v i) (d i)) := by
  refine Column.iterate params ready.width space.dim (fun i => down (s i) (c i) (v i)) p ?_
  intro J a z g t _ sub access idx lt prev
  exact pass false sub (ready.pull access) (space.pull access) (base.pull access) idx lt prev

theorem backward (params : Params e u) (ready : Ready u f)
    (space : Space u f s) (base : Value u f c) (p : Column e f v) :
    Column e f (fun i => up (s i) (c i) (v i) (d i)) := by
  refine Column.iterate params ready.width space.dim (fun i => up (s i) (c i) (v i)) p ?_
  intro J a z g t _ sub access idx lt prev
  have stage := (space.dim.pull access).sub idx.succ
  exact pass true sub (ready.pull access) (space.pull access) (base.pull access) stage
    (fun j => by have := lt j; omega) prev

theorem compute {v : (i : I) → Additive.Table (f i).K (d i)}
    (params : Params e u) (ready : Ready u f) (space : Space u f s)
    (src : Value u f c) (dst : Value u f t) (p : Column e f (fun i => (v i).get)) :
    Column e f (fun i => (Additive.transfer (s i) (c i) (t i) (v i)).get) :=
  (backward params ready space dst (forward params ready space src p)).eq
    (fun i => transfer (s i) (c i) (t i) (v i))

end Uxn.ZK.Proof.Butterfly
