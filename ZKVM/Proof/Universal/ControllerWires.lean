import ZKVM.Proof.Universal.ControllerGates
import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Core

/-! The single prechallenge matrix stores each CPU column once. The
controller's input ports and the memory, argument and write buses all
share those columns through projections. -/
namespace Uxn.ZK.Proof.Universal.Controller.Grid
open Cpu.Air AdjacentAir Geometry
variable {c h d : Nat} {R : Type}

abbrev width (x : PublicInput) := Cpu.PageUnit.width + HostCols.width x.logSteps

theorem size (x : PublicInput) : width x = 2159 + 6*x.logSteps := by
  rw [width,HostCols.size]
  unfold Cpu.PageUnit.width
  omega

def enabled (x : PublicInput) (i : Fin (2^h)) :=
  decide (Padding.base x h ≤ i.val ∧ (Slots.slot i).val = 15)

def port (w : HostCols R d) : ArgumentSlots.PortBits R d :=
  ⟨w.out.query,w.now.phase.work.index,w.now.phase.work.offset,w.payload,w.final⟩

def atHost (host : Matrix c h (HostCols.width d)) (i : Fin (2^h)) :
    HostCols (Scalar c h) d := HostCols.layout (read host i)

def pack (w : Fin (2^h) → HostCols (Scalar c h) d) : Matrix c h (HostCols.width d) :=
  fun j a => HostCols.layout.symm (w (Adjacent.index a)) j

@[simp] theorem atHost_pack (w : Fin (2^h) → HostCols (Scalar c h) d) (i : Fin (2^h)) :
    atHost (pack w) i = w i := by
  change HostCols.layout (HostCols.layout.symm (w (Adjacent.index (Adjacent.row h i)))) = w i
  rw [Adjacent.index_row,Equiv.apply_symm_apply]

def matrix {k l : Nat} (cpu : Matrix c h k) (host : Matrix c h l) :
    Matrix c h (k+l) := Fin.append cpu host

private theorem split (k l : Nat) (m : Matrix c h (k+l)) :
    ∃ (cpu : Matrix c h k) (host : Matrix c h l), m = matrix cpu host := by
  refine ⟨m ∘ Fin.castAdd _,m ∘ Fin.natAdd _,?_⟩
  funext j
  cases j using Fin.addCases with
  | left i => exact (Fin.append_left (m ∘ Fin.castAdd l) (m ∘ Fin.natAdd k) i).symm
  | right i => exact (Fin.append_right (m ∘ Fin.castAdd l) (m ∘ Fin.natAdd k) i).symm

private theorem first_part {k l : Nat} (u : Matrix c h k) (v : Matrix c h l) :
    matrix u v ∘ Fin.castAdd l = u := funext (Fin.append_left u v)

private theorem read_part {k l : Nat} (u : Matrix c h k) (v : Matrix c h l) (i : Fin (2^h)) :
    read (matrix u v) i ∘ Fin.castAdd l = read u i :=
  funext fun j => congrFun (Fin.append_left u v j) _

theorem matrix_split (x : PublicInput) (m : Matrix c h (width x)) :
    ∃ (cpu : Matrix c h Cpu.PageUnit.width) (host : Matrix c h (HostCols.width x.logSteps)),
      m = matrix cpu host := by
  exact split _ _ m

abbrev first (x : PublicInput) : Fin Cpu.PageUnit.width → Fin (width x) :=
  Fin.castAdd (HostCols.width x.logSteps)

def wires (x : PublicInput) : HostCols (Fin (width x)) x.logSteps :=
  HostCols.layout (Fin.natAdd Cpu.PageUnit.width)

structure Valid (x : PublicInput) (y : PublicOutput) (cpu : Matrix c h Cpu.PageUnit.width)
    (host : Matrix c h (HostCols.width x.logSteps)) : Prop where
  cpuOK : (Cpu.PageUnit.air c h).Valid cpu
  enabledAt : ∀ i, (atHost host i).enabled = liftBit (enabled x i)
  localAt : ∀ i, (atHost host i).Valid (Cpu.PageUnit.row.map (read cpu i))
    (Cpu.PageUnit.ctrl.map (read cpu i)) x.args.isEmpty y.exitCode
  entry : (atHost host (Adjacent.start h)).now =
    Link.encode (Scalar c h) x.logSteps (some (Console.initial x,false))
  exit : (atHost host (Adjacent.stop h)).out.next.phase.stopped = 1
  link : ∀ (i : Fin (2^h)) (next : i.val+1 < 2^h),
    (atHost host i).out.next = (atHost host ⟨i.val+1,next⟩).now

variable (x : PublicInput) (cpu : Matrix c h Cpu.PageUnit.width)
    (host : Matrix c h (HostCols.width x.logSteps)) (i : Fin (2^h))

theorem first_eq : matrix cpu host ∘ first x = cpu :=
  first_part cpu host

theorem read_cpu : read (matrix cpu host) i ∘ first x = read cpu i :=
  read_part cpu host i

theorem read_host : (wires x).map (read (matrix cpu host) i) = atHost host i := by
  rw [wires,HostCols.map_layout,atHost]
  exact congrArg HostCols.layout (funext fun j => congrFun (Fin.append_right cpu host j) _)

theorem read_now :
    read (matrix cpu host) i ∘ Link.layout.symm (wires x).now =
      Link.layout.symm (atHost host i).now := by
  rw [← Link.layout_map]
  rw [← read_host x cpu host i]
  rfl

theorem read_next :
    read (matrix cpu host) i ∘ Link.layout.symm (wires x).out.next =
      Link.layout.symm (atHost host i).out.next := by
  rw [← Link.layout_map]
  rw [← read_host x cpu host i]
  rfl

end Uxn.ZK.Proof.Universal.Controller.Grid
