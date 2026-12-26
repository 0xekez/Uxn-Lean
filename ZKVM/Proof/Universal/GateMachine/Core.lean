import ZKVM.Proof.Universal.PublicData.Shape
import ZKVM.Proof.Universal.Producer.Peripherals.Input
import ZKVM.Proof.Universal.AdjacentAir.Slots.Gate

/-! A local machine evaluating the adjacent AIR at an arbitrary point.
The context contains only short data. It has no access to a trace,
a public data stream, or any other opening. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Geometry Producer AdjacentAir
open Uxn.ZK.Proof.Domain (Known)

variable {I J : Type} {u : Env I} {w : Env J} {g : J → I}
  {n c h k l : I → Nat} {x : I → PublicInput} {y : I → PublicOutput}
  {j : (i : I) → Fin (h i+1)} {t : (i : I) → Scalar (c i) (h i)}

structure Statement (u : Env I) (n : I → Nat) (x : I → PublicInput) (y : I → PublicOutput) : Prop where
  security : Count u n
  log : Count u (fun i => (x i).logSteps)
  empty : Bit u (fun i => (x i).args.isEmpty)
  status : Computes u (fun i => Sources.exit (y i).exitCode)

theorem Statement.pull (p : Statement u n x y) (a : Compute.Access u w g) :
    Statement w (n ∘ g) (x ∘ g) (y ∘ g) :=
  ⟨p.security.pull a,p.log.pull a,p.empty.pull a,p.status.pull a⟩

structure Site (u : Env I) (c h : I → Nat) (j : (i : I) → Fin (h i+1))
    (t : (i : I) → Scalar (c i) (h i)) : Prop where
  capacity : Count u c
  height : Count u h
  index : Count u (fun i => (j i).val)
  point : Value u (Producer.F c h) t

namespace Site
variable (p : Site u c h j t)
include p

theorem pull (a : Compute.Access u w g) :
    Site w (c ∘ g) (h ∘ g) (fun i => j (g i)) (fun i => t (g i)) :=
  ⟨p.capacity.pull a,p.height.pull a,p.index.pull a,p.point.pull a⟩

theorem ready : Ready u (Producer.F c h) :=
  Arithmetic.field p.capacity (Count.const u 0) p.height.succ.succ

theorem space : Uxn.ZK.Proof.Domain.Space u (Producer.F c h)
    (fun i => Constraint.subspace (c i) 0 (h i+1)) :=
  Uxn.ZK.Proof.Domain.subspace p.capacity (Count.const u 0) p.height.succ

theorem outside : Value u (Producer.F c h) (fun i => Constraint.outside (c i) 0 (h i+1)) :=
  Uxn.ZK.Proof.Domain.outside p.capacity (Count.const u 0) p.height.succ

end Site

abbrev Rows (c h k : I → Nat) := (i : I) → Fin (k i) → Scalar (c i) (h i)

abbrev Codes (c h k : I → Nat) := (i : I) → Air (grid (c i) (Adjacent.slots (h i))) (Fin (k i))

abbrev Read (u : Env I) (c h : I → Nat) {k : I → Nat} (r : Rows c h k) :=
  Known u (Producer.F c h) (fun i => List.ofFn (r i))

def Checked (_ : Site u c h j t) (v : Codes c h k) :=
  ∀ (r s : Rows c h k), Read u c h r → Read u c h s →
    Known u (Producer.F c h) (fun i => (v i).run (j i) (t i) (r i) (s i))

structure Evaluated (_ : Site u c h j t)
    (v : (i : I) → Layout (c i) (h i) (k i) (l i)) : Prop where
  body : ∀ (r : Rows c h k), Read u c h r →
    Known u (Producer.F c h) (fun i => (v i).body.run (t i) (r i))
  entry : ∀ (r : Rows c h k), Read u c h r →
    Known u (Producer.F c h) (fun i => (v i).entry.run (t i) (r i))
  exit : ∀ (r : Rows c h k), Read u c h r →
    Known u (Producer.F c h) (fun i => (v i).exit.run (t i) (r i))
  input : ∀ (r : Rows c h k), Read u c h r →
    Known u (Producer.F c h) (fun i => List.ofFn ((v i).input.run (r i)))
  output : ∀ (r : Rows c h k), Read u c h r →
    Known u (Producer.F c h) (fun i => List.ofFn ((v i).output.run (r i)))

theorem Checked.append {p : Site u c h j t} {a b : Codes c h k}
    (left : Checked p a) (right : Checked p b) :
    Checked p (fun i => (a i).append (b i)) :=
  fun r s x y => (left r s x y).append (right r s x y)

theorem Checked.rewire {p : Site u c h j t} {a : Codes c h k} (ok : Checked p a)
    (wire : (i : I) → Fin (k i) → Fin (l i))
    (access : ∀ r : Rows c h l, Read u c h r → Read u c h (fun i => r i ∘ wire i)) :
    Checked p (fun i => (a i).rewire (wire i)) :=
  fun r s x y => ok _ _ (access r x) (access s y)

end Uxn.ZK.Proof.Universal.GateMachine
