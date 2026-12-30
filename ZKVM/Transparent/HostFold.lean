import ZKVM.Transparent.BootFold
import ZKVM.Transparent.WordBody
import ZKVM.Transparent.PageMarker

/-! The only translated slot that checks the CPU and host equations is
slot zero. Take its local equations as a prefix, evaluating each group
of host alternatives with one selector per arm. Combine the 34 public
boot columns before interpolation. Keep both controller endpoints. -/
namespace Uxn.ZK.Transparent.HostFold
open Proof.Universal Proof.Universal.Cpu Proof.Universal.Cpu.Air
open Proof.Universal.Controller Proof.Universal.AdjacentAir
open Proof.Universal.AdjacentAir.Peripherals Proof.Universal.Geometry
open private Proof.Segmented.Gates.host Proof.Segmented.Gates.page
  Proof.Segmented.Gates.prepared Proof.Segmented.Gates.controller
  Proof.Segmented.Gates.core Proof.Segmented.Gates.columns from ZKVM.Proof.Segmented.Gates.Selectors
open private Proof.Segmented.Gates.Boot.layout Proof.Segmented.Gates.Boot.layout_eq
  from ZKVM.Proof.Segmented.Gates.Boot
open private Ports.circuit Ports.assemble from ZKVM.Transparent.Ports

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

section
variable {K : Type} [Field K] {k d : Nat}
variable (w : HostCols (Fin k) d) (cpu : Cpu.Row (Fin k)) (ctrl : SlotRouter.Signals (Fin k))
    (empty : Bool) (exit : UInt32) (r : Lane K k)

private def alternatives : GuardFold.Part K :=
  let a := w.map r
  let b := cpu.map r
  let c := ctrl.map r
  let ctx := a.context b c
  let link := Vector.ofFn (Link.layout.symm a.out.next)
  .join (.terms (a.checks b c)) (.guarded a.weights fun i =>
    let arm := arms.get i
    let dst := ctx.destination empty arm
    ctx.requirements exit arm ++ (Controller.equal link.get (Link.layout.symm dst.next) ++
      Controller.equal a.out.write dst.write ++ [a.out.query - dst.query]))

private theorem alternatives_eq :
    (alternatives w cpu ctrl empty exit r).list =
      Proof.Segmented.Gates.host w cpu ctrl empty exit r := rfl

end

variable (c h : Nat) (x : PublicInput) (y : PublicOutput)

@[noinline] private def localChecks :=
  let page := (WordBody.page c h).air.rewire (Grid.first x)
  let clock := Grid.clock c h x (Grid.wires x).enabled
  let check := alternatives (Grid.wires x) (PageUnit.row.map (Grid.first x))
    (PageUnit.ctrl.map (Grid.first x)) x.args.isEmpty y.exitCode (K := Scalar c h)
  (fun t r s => GuardFold.Part.join (.terms (page.run 0 t r s ++ clock.run t r)) (check r), ())

private def edges : Core c h (Grid.width x) x :=
  {Proof.Segmented.Gates.core c h x y with
    layout := {Proof.Segmented.Gates.controller c h x y with body := Block.empty}.air}

private theorem slot {k l : Nat} (v : Layout c h k l) (t : Scalar c h)
    (r s : Lane (Scalar c h) k) : v.air.run 0 t r s = v.same t r := rfl

private theorem core_eq (t : Scalar c h) (r s : Lane (Scalar c h) (Grid.width x)) :
    (Proof.Segmented.Gates.core c h x y).layout.run 0 t r s =
      ((localChecks c h x y).1 t r s).list ++ (edges c h x y).layout.run 0 t r s := by
  simp only [Proof.Segmented.Gates.core,Air.append,slot,edges,localChecks,WordBody.page_eq,GuardFold.Part.list,
    alternatives_eq,Layout.same,Proof.Segmented.Gates.controller,Block.append,
    Proof.Segmented.Gates.prepared,Block.empty,List.nil_append,List.append_assoc]

private def wire := Fin.castAdd 8 ∘ coreWire h (Grid.width x)

private def memory (h k : Nat) := extend (memWire h k) memAux

private def firstChecks (a : Scalar c h) :=
  let v := edges c h x y
  (v.layout.rewire (wire h x)).append <|
  ((bridge v).air.rewire (Fin.castAdd 8)).append
    ((Memory.layout c h a).air.rewire (memory h (Grid.width x)))

private def lastChecks (a : Scalar c h) :=
  ((ArgumentSlots.layout c h x a).air.rewire (extend (argWire h (Grid.width x)) argAux)).append <|
    (Writes.layout (Writes.lift 2 (edges c h x y).writes) (Writes.appended c h (Grid.width x))
      a y.writes).air.rewire (extend (coreWire h (Grid.width x)) writeAux)

private theorem peripherals_eq (a t : Scalar c h)
    (r s : Lane (Scalar c h) (width h (Grid.width x)+8)) :
    (Proof.Segmented.Gates.Boot.peripherals (Proof.Segmented.Gates.core c h x y) y a).run 0 t r s =
      ((localChecks c h x y).1 t (r ∘ wire h x) (s ∘ wire h x)).list ++
      (firstChecks c h x y a).run 0 t r s ++
      BootSlots.residuals c h x (Memory.columns h).slot t (r ∘ memory h (Grid.width x)) ++
      (lastChecks c h x y a).run 0 t r s := by
  rw [Proof.Segmented.Gates.Boot.peripherals,Proof.Segmented.Gates.Boot.layout_eq,
    BootSlots.fastLayout_eq]
  simp only [Air.append,Air.rewire,firstChecks,lastChecks,memory,wire,core_eq,
    BootSlots.layout,slot,Layout.same,BootSlots.block,Block.empty,List.map_nil,List.append_nil,
    List.append_assoc]
  rfl

@[noinline] private def parts (a : Scalar c h) {z : Scalar c h} (plan : Evaluation z) :=
  let front := (localChecks c h x y).1
  let early := firstChecks c h x y a
  let slot := (BootFold.terms plan x (Memory.columns h).slot).1
  let rest := (PageMarker.prepare (OctetProduct.prepare a) x y (lastChecks c h x y a)).1
  let read := Proof.Segmented.Gates.columns (width h (Grid.width x))
  (fun i t r s =>
    let tail := rest i t r s
    if i.val = 0 then
      let u := r ∘ read
      let v := s ∘ read
      GuardFold.Part.join (front t (u ∘ wire h x) (v ∘ wire h x))
        (.terms (early.run 0 t u v ++ slot t (u ∘ memory h (Grid.width x)) ++ tail))
    else .terms tail, ())

open private GuardFold.append from ZKVM.Transparent.GuardFold

private theorem splice {z : Scalar c h} (plan : Evaluation z) (w : Cpu.Slot (Fin k))
    (t : Scalar c h) (r : Lane (Scalar c h) k) (xs ys rest : List (Scalar c h)) :
    fold z (xs ++ (ys ++ ((BootFold.terms plan x w).1 t r ++ rest))) =
      fold z (xs ++ (ys ++ (BootSlots.residuals c h x w t r ++ rest))) := by
  simp only [GuardFold.append,BootFold.terms_eq,BootFold.terms_length]

variable (n : Nat) (a z : Scalar (uxn.cap n x y) (Limits.depth n x))

private theorem parts_eq (plan : Evaluation z)
    (i : Fin (Limits.depth n x+1)) (t : Scalar (uxn.cap n x y) (Limits.depth n x))
    (r s : Lane (Scalar (uxn.cap n x y) (Limits.depth n x)) (uxn.width n x y+14)) :
    fold z ((parts (uxn.cap n x y) (Limits.depth n x) x y a plan).1 i t r s).list =
      fold z ((Ports.circuit n x y true a).run i t r s) := by
  cases i using Fin.cases with
  | zero =>
    simp only [parts,PageMarker.prepare_eq,Ports.circuit,Ports.assemble,Air.append,Air.rewire,Relay.restrict,
      Fin.val_zero,decide_true,if_true,peripherals_eq,GuardFold.Part.list,List.append_assoc]
    apply splice
  | succ i =>
    have ne : i.succ.val ≠ 0 := by simp
    simp only [parts,PageMarker.prepare_eq,Ports.circuit,Ports.assemble,Air.append,Air.rewire,Relay.restrict,
      ne,decide_false,Bool.false_eq_true,if_false,if_true,GuardFold.Part.list]

@[noinline] def compute :=
  let plan := GuardFold.prepare z
  let split := (parts (uxn.cap n x y) (Limits.depth n x) x y a plan.evaluator).1
  (fun i t r s => GuardFold.run plan (split i t r s), ())

theorem compute_eq :
    (compute x y n a z).1 = fun i t r s =>
      (OctetProduct.prepare z).run (((Ports.accelerated n x y).gates a).run i t r s) := by
  funext i t r s
  simp only [compute,GuardFold.run_eq,Evaluation.correct]
  exact parts_eq x y n a z (GuardFold.prepare z).evaluator i t r s

end Uxn.ZK.Transparent.HostFold
