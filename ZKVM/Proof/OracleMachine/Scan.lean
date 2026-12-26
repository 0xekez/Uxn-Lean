import ZKVM.Proof.OracleMachine.Local

/-! An ordered stream of short, adaptive oracle computations. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I : Type} {e : Source I} {n : I → Nat} {mode : Cost.Access}
  {x y : (i : I) → Fin (n i) → Bits} {s : I → Nat → Bits}

theorem Calls.scan (g : I → Nat → Oracle)
    (start : Produces e (fun i => s i 0))
    (rows : Produces e (fun i => records (List.ofFn (x i))))
    (len : Fits e.toClock n) (state : Small e.toClock n s)
    (input : PerRow e.toClock n (fun i j => (x i j).length))
    (step : ∀ {J : Type} {d : Env J} (a : J → I) (j : (k : J) → Fin (n (a k))),
      Poly d.scale (fun k => e.scale (a k)) →
      Computes d (fun k => s (a k) (j k).val) → Computes d (fun k => x (a k) (j k)) →
      Calls (single d) mode (fun k => g (a k) (j k).val)
        (fun k => pair (y (a k) (j k)) (s (a k) ((j k).val+1)))
        (fun k => g (a k) ((j k).val+1))) :
    Calls e mode (fun i => g i 0) (fun i => pair (blocks (y i)) (s i (n i)))
      (fun i => g i (n i)) := by
  let d := inputs e.toClock state input
  have read : Computes d (fun k => pair (s k.1 k.2.val) (x k.1 k.2)) := Computes.data d
  have body := step (d := d) Sigma.fst Sigma.snd Poly.base read.first read.second
  have size : PerRow e.toClock n (fun i j => (y i j).length) :=
    body.small.mono (by intro k; dsimp only; rw [pair_length]; omega)
  obtain ⟨p,t,cost,act⟩ := body
  refine (pure (start.pair rows) mode _).seq ⟨Scan.scan p,_,
    Scan.fit (t := fun i j => t ⟨i,j⟩) len state input size cost.localize,?_⟩
  exact fun i => Scan.run (g := g i) fun j => act ⟨i,j⟩

theorem Calls.pass {u : Env I} (params : Params e u) (g : I → Nat → Oracle)
    (start : Produces e (fun i => s i 0))
    (rows : Produces e (fun i => records (List.ofFn (x i))))
    (len : Fits e.toClock n) (state : Small e.toClock n s)
    (input : PerRow e.toClock n (fun i j => (x i j).length))
    (step : ∀ {J : Type} {d : Env J} (a : J → I) (j : (k : J) → Fin (n (a k))),
      Access u d a → Computes d (fun k => s (a k) (j k).val) →
      Computes d (fun k => x (a k) (j k)) →
      Calls (single d) mode (fun k => g (a k) (j k).val)
        (fun k => pair (y (a k) (j k)) (s (a k) ((j k).val+1)))
        (fun k => g (a k) ((j k).val+1))) :
    Calls e mode (fun i => g i 0) (fun i => pair (blocks (y i)) (s i (n i)))
      (fun i => g i (n i)) := by
  let packed := fun i t => pair (s i t) (u.data i)
  have short : Small e.toClock n packed := by
    obtain ⟨t,p,le⟩ := state
    refine ⟨_,(((Poly.const 2).mul p).add (Poly.const 1)).add (params.size u.small),?_⟩
    intro i j h
    simp only [packed,pair_length]
    have := le i j h
    omega
  have run : Calls e mode (fun i => g i 0) (fun i => pair (blocks (y i)) (packed i (n i)))
      (fun i => g i (n i)) := by
    refine scan g (start.pair params.data) rows len short input ?_
    intro J d a j size prev row
    have access : Access u d a := ⟨prev.second,params.scale.comp a size⟩
    have result := step a j access prev.first row
    exact result.map fun _ l data => data.first.pair
      (data.second.pair (((single_params d).get access.read).pull l))
  exact run.map fun _ _ data => data.first.pair data.second.first

end Uxn.ZK.Proof.Stream
