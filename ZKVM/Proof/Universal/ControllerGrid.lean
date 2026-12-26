import ZKVM.Proof.Universal.ControllerWires
import ZKVM.Proof.Universal.ControllerEndpoints

/-! A host controller advances once on the last row of each active
page. Its link is passed to the next physical row unconditionally,
including at page boundaries. The CPU kernel has its own local links,
which reset at those boundaries. -/
namespace Uxn.ZK.Proof.Universal.Controller.Grid
open Cpu.Air AdjacentAir Geometry
variable {c h : Nat}

def checks (c h : Nat) (x : PublicInput) (y : PublicOutput) :
    Block (Scalar c h) (width x) (budget h) 2 :=
  HostCols.block (wires x) (Cpu.PageUnit.row.map (first x)) (Cpu.PageUnit.ctrl.map (first x))
    x.args.isEmpty y.exitCode (budget h)

def layout (c h : Nat) (x : PublicInput) (y : PublicOutput) :
    Layout c h (width x) (Link.width x.logSteps) where
  body := (clock c h x (wires x).enabled).append (checks c h x y)
  entry := pin (Link.layout.symm (wires x).now)
    (Link.layout.symm (Link.encode (Scalar c h) x.logSteps (some (Console.initial x,false))))
    (budget h)
  exit := pin (fun _ : Fin 1 => (wires x).out.next.phase.stopped) (fun _ => 1) (budget h)
  input := Port.pick (Link.layout.symm (wires x).now)
  output := Port.pick (Link.layout.symm (wires x).out.next)

def core (c h : Nat) (x : PublicInput) (y : PublicOutput) :
    Peripherals.Core c h (width x) x where
  layout := ((Cpu.PageUnit.air c h).rewire (first x)).append (layout c h x y).air
  slot := Cpu.PageUnit.slot.map (first x)
  writes := Port.pick (wires x).out.write
  args := port (wires x)

theorem count (c h : Nat) (x : PublicInput) (y : PublicOutput) :
    (core c h x y).layout.count ≤ 5842 + 38*x.logSteps := by
  have small : (checks c h x y).count ≤ 3510 + 36*x.logSteps := HostCols.count ..
  change (Cpu.PageUnit.air c h).count +
    max (1+(checks c h x y).count+Link.width x.logSteps+1) (Link.width x.logSteps) ≤ _
  rw [Cpu.PageUnit.count,Link.size]
  omega

section
variable {d : Nat} {R S T : Type}
private theorem slot_map (p : Cpu.Slot R) (f : R → S) (g : S → T) :
    (p.map f).map g = p.map (g ∘ f) := rfl
private theorem row_map (p : Cpu.Row R) (f : R → S) (g : S → T) :
    (p.map f).map g = p.map (g ∘ f) := rfl
private theorem signals_map (p : Cpu.SlotRouter.Signals R) (f : R → S) (g : S → T) :
    (p.map f).map g = p.map (g ∘ f) := rfl
private theorem port_map (p : HostCols R d) (f : R → S) :
    (port p).map f = port (p.map f) := rfl
private theorem enabled_map (p : HostCols R d) (f : R → S) :
    f p.enabled = (p.map f).enabled := rfl
private theorem exit_map (p : HostCols R d) (f : R → S) :
    f p.out.next.phase.stopped = (p.map f).out.next.phase.stopped := rfl
end

variable (x : PublicInput) (y : PublicOutput) (cpu : Matrix c h Cpu.PageUnit.width)
    (host : Matrix c h (HostCols.width x.logSteps)) (i : Fin (2^h))

theorem slot_eq : (core c h x y).slot.map (read (matrix cpu host) i) =
    Cpu.PageUnit.slot.map (read cpu i) := by
  simp only [core,slot_map,read_cpu]

theorem args_eq : (core c h x y).args.map (read (matrix cpu host) i) = port (atHost host i) := by
  simp only [core,port_map,read_host]

theorem writes_eq : (core c h x y).writes.run (read (matrix cpu host) i) =
    (atHost host i).out.write := by
  rw [← read_host x cpu host i]
  rfl

theorem checks_iff :
    Vanish ((checks c h x y).run (point c h i) (read (matrix cpu host) i)) ↔
    (atHost host i).Valid (Cpu.PageUnit.row.map (read cpu i))
      (Cpu.PageUnit.ctrl.map (read cpu i)) x.args.isEmpty y.exitCode := by
  rw [checks,HostCols.block_iff,read_host,row_map,signals_map,read_cpu]

private theorem enabled_iff (height : 4 ≤ h) :
    Vanish ((clock c h x (wires x).enabled).run (point c h i) (read (matrix cpu host) i)) ↔
    (atHost host i).enabled = liftBit (enabled x i) := by
  rw [clock_iff height,enabled_map (wires x) (read (matrix cpu host) i),read_host,enabled]

private theorem entry_iff :
    Vanish ((layout c h x y).entry.run (point c h i) (read (matrix cpu host) i)) ↔
    (atHost host i).now = Link.encode (Scalar c h) x.logSteps (some (Console.initial x,false)) := by
  simp only [layout,pin_iff,read_now,Equiv.apply_eq_iff_eq]

private theorem exit_iff :
    Vanish ((layout c h x y).exit.run (point c h i) (read (matrix cpu host) i)) ↔
    (atHost host i).out.next.phase.stopped = 1 := by
  simp only [layout,pin_one]
  rw [exit_map (wires x) (read (matrix cpu host) i),read_host]

private theorem link_iff (j : Fin (2^h)) :
    (layout c h x y).output.run (read (matrix cpu host) i) =
    (layout c h x y).input.run (read (matrix cpu host) j) ↔
    (atHost host i).out.next = (atHost host j).now := by
  simp only [layout,Port.pick,read_next,read_now,Equiv.apply_eq_iff_eq]

theorem valid_iff (height : 4 ≤ h) (x : PublicInput) (y : PublicOutput)
    (cpu : Matrix c h Cpu.PageUnit.width) (host : Matrix c h (HostCols.width x.logSteps)) :
    (core c h x y).layout.Valid (matrix cpu host) ↔ Valid x y cpu host := by
  simp only [core,Air.append_valid,Air.rewire_valid,first_eq,Layout.valid_iff,
    Layout.Sequential,entry_iff,exit_iff,link_iff]
  have main (j) :
      Vanish ((layout c h x y).body.run (point c h j) (read (matrix cpu host) j)) ↔
      (atHost host j).enabled = liftBit (enabled x j) ∧
        (atHost host j).Valid (Cpu.PageUnit.row.map (read cpu j))
          (Cpu.PageUnit.ctrl.map (read cpu j)) x.args.isEmpty y.exitCode := by
    simp only [layout,Block.append,vanish_append,enabled_iff x cpu host j height,checks_iff]
  simp only [main,forall_and]
  constructor
  · rintro ⟨ok,⟨en,body⟩,a,b,l⟩
    exact ⟨ok,en,body,a,b,l⟩
  · intro ok
    exact ⟨ok.cpuOK,⟨ok.enabledAt,ok.localAt⟩,ok.entry,ok.exit,ok.link⟩

end Uxn.ZK.Proof.Universal.Controller.Grid
