import ZKVM.Proof.Universal.Film

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

open Geometry
variable {x : PublicInput} {c h t : Nat} {y : PublicOutput} {u : Frame}

def byte (x : PublicInput) : Frame → Console.Cell
  | none => ⟨0,false⟩
  | some r => cell x.args r.prior r.sample.token

def choice (x : PublicInput) (u : Frame) (en : Bool) :=
  if en then
    match u with
    | none => Arm.padding
    | some r => choose r.prior (device u) (byte x u) r.sample.token
  else .hold

def fill (c h : Nat) (x : PublicInput) (u : Frame) (en : Bool) :=
  let v := typed (Scalar c h) x.logSteps en (before u) (device u) (byte x u)
  let arm := choice x u en
  HostCols.honest (FieldAt c h) x.logSteps en (before u) (device u) (byte x u)
    (v.destination x.args.isEmpty arm) arm

def project {K : Type} {d : Nat} (w : HostCols K d) : ArgumentSlots.PortBits K d :=
  ⟨w.out.query,w.now.phase.work.index,w.now.phase.work.offset,w.payload,w.final⟩

def Satisfied (c h : Nat) (x : PublicInput) (y : PublicOutput) (u : Frame) (en : Bool) :=
  let w := fill c h x u en
  let a := device u
  w.Valid (Row.encode _ a.regs a.accesses a.retire) (a.signals _) x.args.isEmpty y.exitCode ∧
  w.out.next = Link.encode _ _ (if en then following u else before u) ∧
  Writes.Typed w.out.write (if en then u.bind Console.Tick.event else none) ∧
  ArgumentSlots.Reports (project w) (if en then u.bind (fun r => r.request x.args) else none)

theorem fills (c h : Nat) (good : Good x y.exitCode t u) (lt : t < x.steps) (en : Bool) :
    Satisfied c h x y u en := by
  cases en with
  | false =>
    refine ⟨HostCols.complete _ ?_,rfl,⟨rfl,rfl⟩,rfl⟩
    rw [Context.tests,vanish_append,disabled,Result.check_iff]
    exact ⟨rfl,rfl⟩
  | true =>
    cases u with
    | none =>
      refine ⟨HostCols.complete _ ?_,rfl,⟨rfl,rfl⟩,rfl⟩
      rw [Context.tests,vanish_append,legal_iff,Result.check_iff]
      exact ⟨⟨rfl,rfl⟩,rfl⟩
    | some r =>
      obtain ⟨cur,hit,allow⟩ := good
      obtain ⟨valid,dev,_,result⟩ := prepared hit
      let a := make r.prior r.sample.accesses
      let b := cell x.args r.prior r.sample.token
      let arm := choose r.prior a b r.sample.token
      have perm : Permitted y.exitCode r.eof r.sample.token (effect x.args a r.prior) := by
        rw [show effect x.args a r.prior = r.result from result]
        exact allow
      obtain ⟨route,afterEq⟩ := chosen x.args r.prior a y.exitCode r.eof r.sample.token perm
      have q := demand_cell x.args r.prior r.sample.token
      obtain ⟨_,formed⟩ := resolves (Scalar c h) x.logSteps x y.exitCode a b r.eof arm r.prior
        valid route q
      change effect x.args a r.prior = r.result at result
      rw [afterEq,result] at formed
      refine ⟨HostCols.complete _ ?_,formed.next,formed.write,?_⟩
      · rw [Context.tests,vanish_append,legal_iff,Result.check_iff]
        exact ⟨⟨dev,route⟩,rfl⟩
      · exact reports (a := a) cur lt q formed

theorem fill_enabled (x : PublicInput) (u : Frame) (en : Bool) :
    (fill c h x u en).enabled = liftBit en := rfl

theorem fill_input (x : PublicInput) (u : Frame) (en : Bool) :
    (fill c h x u en).now = Link.encode _ _ (before u) := rfl

end Uxn.ZK.Proof.Universal.Controller
