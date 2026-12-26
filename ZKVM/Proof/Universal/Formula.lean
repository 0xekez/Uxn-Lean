import ZKVM.Proof.Universal.GateMachine.Layout

namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry AdjacentAir Proximity
open Uxn.ZK.Proof.Domain (Known)

/- For a fixed-width circuit, carry the machine invariant by computing
in the subring of field elements available from the environment. A
specialization homomorphism then commutes with all CPU equations. -/
variable {I : Type} {u : Env I} {f : I → Binary} (r : Ready u f)

def available : Subring ((i : I) → (f i).K) where
  carrier := {a | Value u f a}
  zero_mem' := Value.zero r.width
  one_mem' := r.one
  add_mem' := fun a b => Value.add a b
  mul_mem' := fun a b => r.mul a b
  neg_mem' := by
    intro x hx
    have neg := (Value.zero r.width).sub (x := fun _ => 0) (y := x) hx
    exact neg.eq (fun i => by simp)

abbrev Term := ↥(available r)

def atInput (i : I) : Term r →+* (f i).K :=
  (Pi.evalRingHom (fun i => (f i).K) i).comp (available r).subtype

theorem terms (xs : List (Term r)) :
    Known u f (fun i => xs.map (atInput r i)) := by
  induction xs with
  | nil => exact Known.none u f
  | cons a xs ih =>
    have val : Value u f (fun i => atInput r i a) := a.property
    exact (Known.singleton val).append ih

theorem lanes {m : Nat} (v : Fin m → Term r) :
    Known u f (fun i => List.ofFn (atInput r i ∘ v)) := by
  apply (terms r (List.ofFn v)).eq
  intro i
  rw [List.map_ofFn]

variable {k : Nat} {v : (i : I) → Fin k → (f i).K}

def wires (ok : Known u f (fun i => List.ofFn (v i))) (j : Fin k) : Term r :=
  ⟨fun i => v i j,ok.lookup r.width (fun _ => j) (Count.const u j.val)⟩

theorem wired (ok : Known u f (fun i => List.ofFn (v i))) (i : I) :
    atInput r i ∘ wires r ok = v i := rfl

end Uxn.ZK.Proof.Universal.GateMachine
