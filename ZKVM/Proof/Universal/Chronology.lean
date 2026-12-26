import ZKVM.Proof.Universal.Position

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

open Geometry Slots
variable {x : PublicInput} {c h : Nat} {y : PublicOutput}

/-- The semantic interface to the grid after interpreting each page.
The next link is observed at every physical slot. Only slot fifteen in
the suffix is allowed to commit a new transaction. -/
structure Board (c h : Nat) (x : PublicInput) where
  host : Fin (2^h) → HostCols (Scalar c h) x.logSteps
  device : Fin (2^h) → Data

namespace Board
variable (v : Board c h x)

def link (i : Nat) : Link (Scalar c h) x.logSteps :=
  if lt : i < 2^h then (v.host ⟨i,lt⟩).now
  else (v.host ⟨2^h-1,by have := Nat.two_pow_pos h; omega⟩).out.next

theorem link_at (i : Fin (2^h)) : v.link i.val = (v.host i).now := by
  rw [link,dif_pos i.isLt]

def args (i : Fin (2^h)) : ArgumentSlots.PortBits (Scalar c h) x.logSteps :=
  let w := v.host i
  ⟨w.out.query,w.now.phase.work.index,w.now.phase.work.offset,w.payload,w.final⟩

structure Checked (y : PublicOutput) : Prop where
  initial : v.link 0 = Link.encode _ _ (reset x)
  endFlag : (v.link (2^h)).phase.stopped = 1
  edge : ∀ i, v.link (i.val+1) = (v.host i).out.next
  page : ∀ i, (v.device i).Valid
  host : ∀ i, (v.host i).Valid
    (Row.encode _ (v.device i).regs (v.device i).accesses (v.device i).retire)
    ((v.device i).signals _) x.args.isEmpty y.exitCode
  enable : ∀ i, (v.host i).enabled = liftBit (enabled x i)
  lookup : ∀ i p, ArgumentSlots.Reports (v.args i) (some p) → p ∈ Arguments.table x
  order : ∀ events : Writes.Samples h, (∀ i, Writes.Typed (v.host i).out.write (events i)) →
    Writes.writes events = y.writes

variable {v} (ok : v.Checked y) (height : bootClockBits x ≤ h)
include ok
theorem hold {i : Fin (2^h)} {s : Status} (quiet : enabled x i = false)
    (prior : v.link i.val = Link.encode _ _ s) :
    v.link (i.val+1) = Link.encode _ _ s ∧ Writes.Typed (v.host i).out.write none := by
  rw [v.link_at] at prior
  have flag := ok.enable i
  rw [quiet] at flag
  obtain ⟨b,arm,_,_,test⟩ := HostCols.sound (FieldAt c h) flag prior
    (a := v.device i) rfl rfl (ok.host i)
  have p := paused x.args.isEmpty _ test
  exact ⟨(ok.edge i).trans p.next,p.write⟩

include height
theorem commit {i : Fin (2^h)} {s : Status} (ready : enabled x i = true)
    (prior : v.link i.val = Link.encode _ _ s) (cur : current x (tick x i) s) :
    ∃ u w q, Advances x y.exitCode (v.device i) s w q u ∧
      v.link (i.val+1) = Link.encode _ _ u ∧
      Writes.Typed (v.host i).out.write w ∧ current x (tick x i+1) u := by
  rw [v.link_at] at prior
  have flag := ok.enable i
  rw [ready] at flag
  obtain ⟨b,arm,value,last,test⟩ := HostCols.sound (FieldAt c h) flag prior
    (a := v.device i) rfl rfl (ok.host i)
  rw [ok.edge]
  apply live (ok.page i) cur (tick_limit height i) _ test
  intro p hit
  apply ok.lookup i p
  simp only [args,prior,value,last]
  exact hit

theorem reachable (i : Fin (2^h)) :
    ∃ s, v.link i.val = Link.encode _ _ s ∧ current x (tick x i) s := by
  rcases i with ⟨n,lt⟩
  induction n with
  | zero => exact ⟨reset x,ok.initial,[],rfl⟩
  | succ i ih =>
    let j : Fin (2^h) := ⟨i,by omega⟩
    obtain ⟨s,hs,cur⟩ := ih j.isLt
    rw [tick_next height j ⟨i+1,lt⟩ rfl]
    cases mark : enabled x j with
    | false => exact ⟨s,(hold ok mark hs).1,cur⟩
    | true =>
      obtain ⟨u,_,_,_,next,_,c⟩ := commit ok height mark hs cur
      exact ⟨u,next,c⟩
end Board

end Uxn.ZK.Proof.Universal.Controller
