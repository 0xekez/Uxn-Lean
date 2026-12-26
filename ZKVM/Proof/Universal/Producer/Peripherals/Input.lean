import ZKVM.Proof.Universal.Producer.Gates
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Binding
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Witness

/-! A processor supplies one stream of its own physical columns and
three computable port views. The semantic linkage in Core.Honest
determines all chronological accesses, writes and argument requests. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir
open Uxn.ZK.Proof.Domain (Known)
open Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals (Core)

variable {I : Type} {c h k : I → Nat} {x : I → PublicInput}

abbrev Cores (c h k : I → Nat) (x : I → PublicInput) :=
  (i : I) → Core (c i) (h i) (k i) (x i)

abbrev Sources (c h k : I → Nat) :=
  (i : I) → AdjacentAir.Peripherals.Source (c i) (h i) (k i)

def View (u : Env I) {m : I → Nat}
    (p : (i : I) → (Fin (k i) → Scalar (c i) (h i)) → Fin (m i) → Scalar (c i) (h i)) :=
  ∀ ⦃J : Type⦄ ⦃z : Env J⦄ (g : J → I) (r : (i : J) → Fin (k (g i)) → Scalar (c (g i)) (h (g i))),
    Compute.Access u z g →
    Known z (F (c ∘ g) (h ∘ g)) (fun i => List.ofFn (r i)) →
    Known z (F (c ∘ g) (h ∘ g)) (fun i => List.ofFn (p (g i) (r i)))

structure Ports (u : Env I) (v : Cores c h k x) : Prop where
  slot : View (c := c) (h := h) u (fun i r => Cpu.Slot.layout.symm ((v i).slot.map r))
  writes : View (c := c) (h := h) u (fun i => (v i).writes.run)
  args : View (c := c) (h := h) u (fun i r => ArgumentSlots.lanes.symm ((v i).args.map r))

structure Input (e : Uxn.ZK.Proof.Stream.Source I) (u : Env I) (v : Cores c h k x) (s : Sources c h k) : Prop where
  rows : Batch.Matrix e (F c h) (fun i => (s i).rows)
  ports : Ports u v

variable {J : Type} {e : Uxn.ZK.Proof.Stream.Source I} {a : Uxn.ZK.Proof.Stream.Source J} {u : Env I} {z : Env J}
    {v : Cores c h k x} {s : Sources c h k} {g : J → I}

theorem Ports.pull (p : Ports u v) (access : Compute.Access u z g) :
    Ports z (fun i => v (g i)) where
  slot := by intro K y f r l; exact p.slot (g ∘ f) r (access.trans l)
  writes := by intro K y f r l; exact p.writes (g ∘ f) r (access.trans l)
  args := by intro K y f r l; exact p.args (g ∘ f) r (access.trans l)

theorem Input.pull (p : Input e u v s) (link : Link e a g) (access : Compute.Access u z g) :
    Input a z (fun i => v (g i)) (fun i => s (g i)) :=
  ⟨p.rows.pull link,p.ports.pull access⟩

end Uxn.ZK.Proof.Universal.Producer.Peripherals
