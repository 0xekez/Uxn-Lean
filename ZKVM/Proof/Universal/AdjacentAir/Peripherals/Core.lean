import ZKVM.Proof.Universal.AdjacentAir.Peripherals.Air
import ZKVM.Proof.Universal.AdjacentAir.ArgumentSlots
import ZKVM.Proof.Universal.AdjacentAir.BootSlots.Split
import ZKVM.Proof.Universal.AdjacentAir.Writes.Fixed

/-! A processor core needs no challenge or auxiliary columns. Its
physical slot is observed only on the CPU suffix. Writes and argument
polls are events on the entire row grid, including the idle prefix. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals
open Geometry Cpu.Air

structure Core (c h k : Nat) (x : PublicInput) where
  layout : Air (Geometry.grid c (Adjacent.slots h)) (Fin k)
  slot : Cpu.Slot (Fin k)
  writes : Port (Scalar c h) k 10
  args : ArgumentSlots.PortBits (Fin k) x.logSteps

structure Source (c h k : Nat) where
  rows : Matrix c h k
  requests : ArgumentSlots.Requests
  events : Writes.Samples h

variable {c h k : Nat} {x : PublicInput}

namespace Core
variable (v : Core c h k x)

def SuffixLinked (m : Matrix c h k) (height : bootClockBits x ≤ h) (rs : List Sample) :=
  ∀ (n : Fin x.steps) (j : Fin 16), v.slot.map (read m (BootSlots.index height n j)) =
    Cpu.Slot.encode (Scalar c h) (rs[n.val]?.bind (fun r => r.accesses[j.val]?))

def ArgumentsOK (m : Matrix c h k) :=
  ∀ i p, ArgumentSlots.Reports (v.args.map (read m i)) (some p) → p ∈ Arguments.table x

def WritesOK (m : Matrix c h k) (y : PublicOutput) :=
  ∀ events, Writes.Linked v.writes m events → Writes.writes events = y.writes

def Sound (height : bootClockBits x ≤ h) (y : PublicOutput) :=
  ∀ m, v.layout.Valid m → v.ArgumentsOK m → v.WritesOK m y →
    ∃ rs, Links cpu x.steps (start x) false rs y ∧ Padding.Fits x rs ∧
      v.SuffixLinked m height rs

structure Honest (height : bootClockBits x ≤ h) (y : PublicOutput) (rs : List Sample)
    (s : Source c h k) : Prop where
  valid : v.layout.Valid s.rows
  slots : v.SuffixLinked s.rows height rs
  size : s.requests.length = 2^h
  reports : ∀ i, ArgumentSlots.Reports (v.args.map (read s.rows i))
    (s.requests[i.val]?.getD none)
  sublist : (s.requests.filterMap id).Sublist (Arguments.table x)
  linked : Writes.Linked v.writes s.rows s.events
  ordered : Writes.writes s.events = y.writes

end Core

def width (h k : Nat) := k+(Memory.width h+1)

abbrev Before (c h k : Nat) := Matrix c h (width h k)
abbrev After (c h : Nat) := Matrix c h 8

theorem width_eq (h k : Nat) : width h k = k+179+4*h := by
  rw [width,Memory.width_eq]
  omega

end Uxn.ZK.Proof.Universal.AdjacentAir.Peripherals
