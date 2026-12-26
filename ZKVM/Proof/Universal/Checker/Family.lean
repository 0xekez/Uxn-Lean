import ZKVM.Proof.Universal.Checker.Local

/-! All transcript processing, packet indexing, interpolations, random
weights, domain operations and byte limits are compiled uniformly.
The public family supplies its dimensions and local layout. -/
namespace Uxn.ZK.Proof.Universal.Family
open Compute Uxn.ZK.Proof.Stream Sources

variable {W : Type} {front : Front W} (f : Family front)

def Layout := ∀ {I : Type} {e : Source I} {u : Env I} {n : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput},
    Header e n x → Stream.Produces e (fun i => Code.bits (y i)) → Params e u →
    Count u n → Count u (fun i => (f.task (n i) (x i) (y i)).capacity) →
    Count u (fun i => (f.task (n i) (x i) (y i)).height) →
    Count u (fun i => (f.task (n i) (x i) (y i)).base) →
    Count u (fun i => (f.task (n i) (x i) (y i)).aux) →
    Count u (fun i => (f.task (n i) (x i) (y i)).slots) →
    Checker.Layout e u (fun i => (f.task (n i) (x i) (y i)).circuit)

variable {f}

theorem Layout.test (layout : f.Layout) : f.LocalTest := by
  intro I e u n x y header out q pn pc ph pk pl ps
  exact (layout (y := y) header out q pn pc ph pk pl ps).localTest pn pc ph pk pl ps

theorem verifier (sim : Simulation) (shape : f.Shape) (layout : f.Layout) :
    ChecksBytes (f.argument sim) :=
  checker sim shape layout.test

end Uxn.ZK.Proof.Universal.Family
