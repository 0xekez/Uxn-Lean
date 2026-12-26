import ZKVM.Proof.Butterfly.Transfer

/-! Compute every field operation needed by one butterfly. -/
namespace Uxn.ZK.Proof.Butterfly
open Proximity Compute Arithmetic Domain Uxn.ZK.Proof.Additive

variable {I : Type} {u : Env I} {f : I → Binary} {d r : I → Nat}
  {s : (i : I) → Cube (f i) (d i)} {c : (i : I) → (f i).K}
  {x : (i : I) → VectorBits (d i)} {v : (i : I) → VectorBits (d i) → (f i).K}

theorem direction (size : Count u d) (idx : Count u r) :
    Computes u (fun i => List.ofFn (mask (d i) (r i))) := by
  refine Compute.ofFn size _ ?_
  intro J a g j access pos
  exact (idx.pull access).eq pos

theorem position (ready : Ready u f) (space : Space u f s)
    (base : Value u f c) (idx : Count u r) (lt : ∀ i, r i < d i)
    (addr : Computes u (fun i => List.ofFn (x i))) :
    Value u f (fun i => point (s i) (c i) (x i) (r i)) := by
  let line := fun i => axes (s i) ++ [values (s i) (c i) (x i)]
  have row : Known u f line :=
    Known.append space (Known.singleton ((space.point ready.width addr).add base))
  have work := row.many ready idx (by intro i; simp [line]; have := lt i; omega)
  have bound (i : I) : d i-r i < ((cut (f i))^[r i] (line i)).length := by
    rw [many_length]
    simp only [line,List.length_append,axes_length,List.length_singleton]
    have := lt i
    omega
  have a := work.get ready.width (fun i => ⟨_,bound i⟩) (space.dim.sub idx)
  refine a.eq fun i => ?_
  rw [point,List.getElem?_eq_getElem (bound i)]
  rfl

theorem spacing (ready : Ready u f) (space : Space u f s)
    (idx : Count u r) (lt : ∀ i, r i < d i) :
    Value u f (fun i => delta (s i) (r i)) := by
  have work := Known.many space ready idx (fun i => by rw [axes_length]; exact (lt i).le)
  exact work.head ready.width (fun i => by rw [many_length,axes_length]; exact Nat.sub_pos_of_lt (lt i))

theorem evaluate (dir : Bool) (ready : Ready u f) (space : Space u f s)
    (base : Value u f c) (idx : Count u r) (lt : ∀ i, r i < d i)
    (addr : Computes u (fun i => List.ofFn (x i)))
    (a : Value u f (fun i => v i (x i)))
    (b : Value u f (fun i => v i (mate (x i) (r i)))) :
    Value u f (fun i => step dir (s i) (c i) (r i) (v i) (x i)) := by
  have p := position ready space base idx lt addr
  have k := spacing ready space idx lt
  have high := addr.atBit idx
  cases dir
  · exact Value.select high (ready.div (a.sub b) k) (a.sub (ready.mul p (ready.div (b.sub a) k)))
  · exact Value.select high (b.add (ready.mul p a)) (a.add (ready.mul p b))

end Uxn.ZK.Proof.Butterfly
