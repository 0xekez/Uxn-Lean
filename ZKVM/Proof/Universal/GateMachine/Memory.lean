import ZKVM.Proof.Universal.GateMachine.MemoryLocal

/-! Append both permutation recurrences, their boundaries and the two
carried product lanes to the local memory evaluator. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry Proximity AdjacentAir
open Uxn.ZK.Proof.Domain (Known)

variable {I : Type} {u : Env I} {f : I → Binary} {c h : I → Nat}
    {j : (i : I) → Fin (h i+1)} {t a : (i : I) → Scalar (c i) (h i)}

private theorem pair {v : (i : I) → Fin 2 → (f i).K}
    (x : Value u f (fun i => v i 0)) (y : Value u f (fun i => v i 1)) :
    Vec u f v := by
  refine ((Known.singleton x).append (Known.singleton y)).eq ?_
  intro i
  simp only [List.ofFn_succ,List.ofFn_zero]
  rfl

private theorem aux (w : Width u f) {r : (i : I) → Fin (Memory.width (h i)+4) → (f i).K}
    (data : Vec u f r) (n : Fin 4) :
    Value u f (fun i => r i (Fin.natAdd (Memory.width (h i)) n)) := by
  have width : Count u (fun i => Memory.width (h i)) :=
    ((Vec.size data).sub (.const _ 4)).congr fun _ => by simp
  exact data.lookup w _ (width.add (.const _ n.val))

private theorem products (p : Site u c h j t) (alpha : Value u (Producer.F c h) a) :
    Evaluated p (fun i => Scan.layout (Memory.streams (h i)) (c i) (h i) (a i)) where
  body r data := by
    have all := cells p.ready.width p.height data
    have field := p.ready
    have left := all.source.pack field
    have right := all.current.pack field
    have x := aux field.width data
    simp only [Scan.layout,Scan.body]
    apply pair
    · exact (x 2).sub (field.mul (x 0) (alpha.sub left))
    · exact (x 3).sub (field.mul (x 1) (alpha.sub right))
  entry r data := by
    have x := aux p.ready.width data
    simp only [Scan.layout,Scan.entry]
    apply pair
    · exact (x 0).sub p.ready.one
    · exact (x 1).sub p.ready.one
  exit r data := by
    have x := aux p.ready.width data
    exact Known.singleton ((x 2).sub (x 3))
  input r data := by
    have x := aux p.ready.width data
    apply pair
    · exact x 0
    · exact x 1
  output r data := by
    have x := aux p.ready.width data
    apply pair
    · exact x 2
    · exact x 3

theorem memory (p : Site u c h j t) (alpha : Value u (Producer.F c h) a) :
    Evaluated p (fun i => Memory.layout (c i) (h i) (a i)) :=
  (primary p).combine (products p alpha)

end Uxn.ZK.Proof.Universal.GateMachine
