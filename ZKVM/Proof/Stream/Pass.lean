import ZKVM.Proof.Stream.Cost

/-!
Lift a small accumulator update to a full pass. The local routine
receives the previous state and the next record. The index is for
the proof only, so counting rows requires an explicit counter.
-/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I : Type} {e : Source I} {n : I → Nat}
  {x y : (i : I) → Fin (n i) → Bits} {s : I → Nat → Bits}

def inputs (c : Clock I) {n : I → Nat} {s : I → Nat → Bits}
    {x : (i : I) → Fin (n i) → Bits}
    (state : Small c n s) (input : PerRow c n (fun i j => (x i j).length)) :
    Env (Row n) where
  scale a := c.scale a.1
  data a := pair (s a.1 a.2.val) (x a.1 a.2)
  small := by
    have h := state.before
    unfold PerRow at h input
    simp only [pair_length]
    exact (((Poly.const 2).mul h).add (Poly.const 1)).add input

theorem Produces.scan
    (start : Produces e (fun i => s i 0))
    (rows : Produces e (fun i => records (List.ofFn (x i))))
    (len : Fits e.toClock n) (state : Small e.toClock n s)
    (input : PerRow e.toClock n (fun i j => (x i j).length))
    (step : ∀ {J : Type} {d : Env J} (a : J → I) (j : (k : J) → Fin (n (a k))),
      Poly d.scale (fun k => e.scale (a k)) →
      Computes d (fun k => s (a k) (j k).val) → Computes d (fun k => x (a k) (j k)) →
      Computes d (fun k => Compiler.pair (y (a k) (j k)) (s (a k) ((j k).val+1)))) :
    Produces e (fun i => Compiler.pair (blocks (y i)) (s i (n i))) := by
  let d := inputs e.toClock state input
  have read : Computes d (fun k => Compiler.pair (s k.1 k.2.val) (x k.1 k.2)) := Computes.data d
  have body := step (d := d) Sigma.fst Sigma.snd Poly.base read.first read.second
  have size := body.first.small
  obtain ⟨p,t,cost,act⟩ := body
  exact (start.pair rows).apply (Scan.scan p)
    (Scan.fit (t := fun i j => t ⟨i,j⟩) len state input size cost)
    (fun i => Scan.carries fun j => act ⟨i,j⟩)

theorem Produces.pass {u : Env I} (params : Produces e u.data)
    (scale : Poly e.scale u.scale) (start : Produces e (fun i => s i 0))
    (rows : Produces e (fun i => records (List.ofFn (x i))))
    (len : Fits e.toClock n) (state : Small e.toClock n s)
    (input : PerRow e.toClock n (fun i j => (x i j).length))
    (step : ∀ {J : Type} {d : Env J} (a : J → I) (j : (k : J) → Fin (n (a k))),
      Access u d a → Computes d (fun k => s (a k) (j k).val) →
      Computes d (fun k => x (a k) (j k)) →
      Computes d (fun k => Compiler.pair (y (a k) (j k)) (s (a k) ((j k).val+1)))) :
    Produces e (fun i => Compiler.pair (blocks (y i)) (s i (n i))) := by
  let packed := fun i t => Compiler.pair (s i t) (u.data i)
  have short : Small e.toClock n packed := by
    obtain ⟨t,p,le⟩ := state
    have small := u.small.comp id scale
    refine ⟨_,(((Poly.const 2).mul p).add (Poly.const 1)).add small,?_⟩
    intro i j h
    simp only [packed,pair_length,id]
    have := le i j h
    omega
  have run : Produces e (fun i => Compiler.pair (blocks (y i)) (packed i (n i))) := by
    refine scan (start.pair params) rows len short input ?_
    intro J d a j size prev row
    have access : Access u d a := ⟨prev.second,scale.comp a size⟩
    have result := step a j access prev.first row
    exact result.first.pair (result.second.pair access.read)
  exact run.first.pair run.second.first

end Uxn.ZK.Proof.Stream
