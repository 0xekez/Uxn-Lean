import ZKVM.Proof.OracleMachine.Frames

/-! A short input gets a unit length factor. Deterministic passes
on such inputs and the polynomial-time calculus are interchangeable. -/
namespace Uxn.ZK.Proof.Stream
open Compute
variable {I J : Type} {u : Env I} {z : Env J} {a : J → I} {x : I → Bits}

def single (u : Env I) : Source I :=
  ⟨⟨u.scale,fun _ => 1,fun _ => Nat.zero_lt_one⟩,u.data,Fits.small u.small⟩

theorem Fits.localize {t : I → Nat} (h : Fits (single u).toClock t) : Poly u.scale t := by
  obtain ⟨p,h,b⟩ := h
  exact h.mono fun i => by simpa [single] using b i

theorem Produces.local (h : Produces (single u) x) : Computes u x := by
  obtain ⟨p,t,cost,act⟩ := h
  exact ⟨p,t,cost.localize,act⟩

theorem single_params (u : Env I) : Params (single u) u :=
  ⟨Produces.data _,Poly.base⟩

theorem Calls.small {mode : Cost.Access} {g h : I → Oracle} (p : Calls (single u) mode g x h) :
    Poly u.scale (fun i => (x i).length) := p.fits.localize

end Uxn.ZK.Proof.Stream
