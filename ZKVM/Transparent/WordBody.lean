import ZKVM.Transparent.WireRing
import ZKVM.Transparent.Ports
import ZKVM.Proof.Universal.Hom

/-! Run the 1,925 CPU equations on native lanes. Arithmetic stays in
the same field even on a non-Boolean row of a shifted coset. -/
namespace Uxn.ZK.Transparent.WordBody
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Cpu Proof.Universal.Cpu.Air
open Proof.Universal.AdjacentAir Proof.Universal.Wide Proof.Proximity.Binary
open private Proof.Segmented.Gates.read Proof.Segmented.Gates.read_eq
  Proof.Segmented.Gates.routed Proof.Segmented.Gates.kernel Proof.Segmented.Gates.page
  from ZKVM.Proof.Segmented.Gates.Selectors
open private Ports.replace Ports.replace_eq from ZKVM.Transparent.Ports
open scoped WireRing

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Keep the ring as a single argument. Specializing the full CPU here can
reconstruct the transported zero and one inside individual gates. -/
@[noinline, nospecialize] private def original {K : Type} [CommRing K] (a : Lane K 1605) (b : Lane K 32) :=
  (Proof.Segmented.Gates.read a).portResiduals b

@[noinline] def native (a : Lane WireRing.F 1605) (b : Lane WireRing.F 32) :=
  (original (W512.ofBits ∘ a) (W512.ofBits ∘ b)).map WireRing.hom

theorem native_eq (a : Lane WireRing.F 1605) (b : Lane WireRing.F 32) :
    native a b = original a b := by
  have lane {d : Nat} (v : Lane WireRing.F d) : WireRing.hom ∘ (W512.ofBits ∘ v) = v :=
    funext fun _ => WireRing.read _
  simp only [native,original,Proof.Segmented.Gates.read_eq,Body.hom_port,
    ← Body.read_map WireRing.hom (map_zero _),lane]

private abbrev Base (i : Nat) := (Packed.binary (Packed.correct i)).K

private def choose (i : Nat) : Lane (Base i) 1605 → Lane (Base i) 32 → List (Base i) :=
  if eq : i = 9 then by subst i; exact native else original

private theorem choose_eq (i : Nat) : choose i = original := by
  unfold choose
  split
  · subst i
    exact funext fun a => funext (native_eq a)
  · rfl

variable (c h : Nat)

def run : Lane (Scalar c h) 1605 → Lane (Scalar c h) 32 → List (Scalar c h) :=
  choose ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1)

theorem run_eq : run c h = original := choose_eq _

private def routed {k : Nat} (a : Port (Scalar c h) k 1605) (b : Port (Scalar c h) k 32) :=
  Ports.replace (Proof.Segmented.Gates.routed (budget h) a b)
    (fun _ v => run c h (a.run v) (b.run v)) (by rw [run_eq]; rfl)

private theorem routed_eq {k : Nat} (a : Port (Scalar c h) k 1605) (b : Port (Scalar c h) k 32) :
    routed c h a b = Proof.Segmented.Gates.routed (budget h) a b := Ports.replace_eq ..

private def kernel : Slots.Kernel c h PageUnit.width 1701 :=
  let m := Slots.Product.kernel (Repeated.multiplier.map PageUnit.cpuCols) c h
  let main := Port.pick (K := Scalar c h) (PageUnit.cpuCols ∘ Repeated.primary)
  { step := m.step.append (routed c h main (Port.pick (PageUnit.cpuCols ∘ Repeated.z)))
    entry := m.entry
    exit := m.exit
    input := m.input.append main
    output := m.output.append main }

def page :=
  PageUnit.join (kernel c h)
    (SlotRouter.kernel PageUnit.row.slots PageUnit.ctrl PageUnit.aux PageUnit.slot c h)

theorem page_eq : page c h = Proof.Segmented.Gates.page c h := by
  simp only [page,kernel,routed_eq]
  rfl

end Uxn.ZK.Transparent.WordBody
