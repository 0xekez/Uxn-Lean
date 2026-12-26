import ZKVM.Proof.Universal.Limits
import ZKVM.Proof.Universal.Relay.Proof
import ZKVM.Proof.Universal.Ticks
import ZKVM.Proof.Universal.Privacy.Private
import ZKVM.Proof.Universal.TraceFast

/-! Compile the local host/CPU transition relation, including its
register links, into the whole statement. This module chooses the
dimensions, attaches the three independent semantic checks to a single
prechallenge matrix and derives both the algebraic and privacy theorems. -/
namespace Uxn.ZK.Proof.Universal
open AdjacentAir Geometry

/-- Obligations on the local transition circuit. All I/O except the
stdin byte and register/stack states is checked against the statement
by the surrounding permutation and ordered write arguments. -/
structure Processor where
  columns : Size.Quantity
  count : Size.Quantity
  widthPoly : Size.Poly columns
  countPoly : Size.Poly count
  build : ∀ n c x y, Peripherals.Core c (Limits.depth n x) (columns n x y) x
  pageCols : PublicInput → Nat
  hostCols : PublicInput → Nat
  routing : ∀ n c x y, Relay.Routing (build n c x y) (pageCols x) (hostCols x)
  wires : ∀ n x y, pageCols x + hostCols x ≤ columns n x y
  source : ∀ n c x y, List Sample → Peripherals.Source c (Limits.depth n x) (columns n x y)
  size : ∀ n c x y, (build n c x y).layout.count ≤ count n x y
  honest : ∀ n c x y rs (rom : x.rom.size ≤ 0xff00),
    Console.Path x.args x.steps (Console.initial x) false rs y →
    (build n c x y).Honest (Limits.schedule n rom) y rs (source n c x y rs)
  sound : ∀ n c x y (rom : x.rom.size ≤ 0xff00),
    (build n c x y).Sound (Limits.schedule n rom) y

namespace Processor
variable (p : Processor)

def width (n : Nat) (x : PublicInput) (y : PublicOutput) :=
  Peripherals.width (Limits.depth n x) (p.columns n x y)

def gates (n : Nat) (x : PublicInput) (y : PublicOutput) :=
  p.count n x y + 246 + 3*Limits.depth n x

def cap (n : Nat) (x : PublicInput) (y : PublicOutput) :=
  Limits.cap n x (p.width n x y+14) (p.gates n x y)

abbrev F (n : Nat) (x : PublicInput) (y : PublicOutput) :=
  FieldAt (p.cap n x y) (Limits.depth n x)

theorem capacity (n : Nat) (x : PublicInput) (y : PublicOutput) :
    Parameters.need n (Limits.depth n x) (p.width n x y+14) (p.gates n x y) ≤ (p.F n x y).width :=
  le_trans (le_max_left ..) (Limits.wide ..)

theorem widthPoly' : Size.Poly (fun n x y => p.width n x y+14) := by
  simp only [width,Peripherals.width_eq]
  exact ((p.widthPoly.add (.const 179)).add ((Size.Poly.const 4).mul Limits.small)).add (.const 14)

theorem gatesPoly : Size.Poly p.gates :=
  (p.countPoly.add (.const 246)).add ((Size.Poly.const 3).mul Limits.small)

def circuit (n : Nat) (x : PublicInput) (y : PublicOutput) :
    Circuit n (p.cap n x y) (Limits.depth n x) (p.width n x y) 14 (Limits.depth n x+1) where
  slots := Adjacent.slots _
  gates := Relay.gates (p.routing n (p.cap n x y) x y) y
  localRight := Relay.locality (p.routing n (p.cap n x y) x y) y
  wide := by
    have := p.capacity n x y
    unfold Parameters.need F at this
    unfold FriSupport.foldExtra
    omega
  mix := Parameters.mixing (p.capacity n x y)
  size z := by
    rw [Relay.count]
    have := p.size n (p.cap n x y) x y
    have bd := p.capacity n x y
    unfold Parameters.need F at bd
    apply le_trans _ ((Parameters.fits (p.gates n x y)).trans ?_)
    · unfold gates
      omega
    · apply Nat.pow_le_pow_right (by decide : 0 < 2)
      unfold scalarExtra
      omega

def instanceAt (n : Nat) (x : PublicInput) (y : PublicOutput) : Instance n :=
  ⟨_,_,_,_,_,p.circuit n x y⟩

def assignment (n : Nat) (x : PublicInput) (y : PublicOutput) (t : Trace) :
    (p.instanceAt n x y).Witness :=
  Relay.extend (p.routing n (p.cap n x y) x y)
    (Peripherals.witness x t.rows (p.source n (p.cap n x y) x y t.rows))

theorem honestAt (n : Nat) (x : PublicInput) (y : PublicOutput) (t : Trace)
    (ok : execution.valid x y t) : (p.circuit n x y).Honest (p.assignment n x y t) := by
  obtain ⟨rom,links,chain,perm⟩ := ok
  have path := (Console.path_iff x).mpr links
  let c := p.cap n x y
  exact Relay.honest (p.routing n c x y) y (p.circuit n x y)
    (Peripherals.witness x t.rows (p.source n c x y t.rows)) (fun _ _ ok => ok)
    (Peripherals.complete (p.honest n c x y _ rom path) rom (Limits.cells n x)
      ⟨links.bounded,path.accesses⟩ (sort_correct.2.2 _ _ _ perm chain))

private theorem losses {n h k d c t : Nat}
    (ok : Parameters.need n h k d ≤ (FieldAt c h).width) (small : t ≤ k) :
    2^h + 2^h + 2^h + t ≤ 2^(2*n+scalarExtra n c h) := by
  let r := Parameters.bits (k+(h+1)*2)
  have fits : t ≤ 2^r := (small.trans (Nat.le_add_right ..)).trans (Parameters.fits _)
  have room : max (h+2) r + 1 ≤ 2*n+scalarExtra n c h := by
    unfold Parameters.need at ok
    unfold r scalarExtra
    omega
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left (h+2) r)
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right (h+2) r)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) room)
  rw [pow_add] at a
  rw [Nat.pow_succ]
  omega

theorem binding (n : Nat) (x : PublicInput) (y : PublicOutput) :
    (p.circuit n x y).Binding (∃ t, execution.valid x y t) := by
  have ok := p.capacity n x y
  intro b
  refine (Outside.and
    (Peripherals.implication (p.build n (p.cap n x y) x y) y
      (fun rom => Limits.schedule n rom) (Limits.cells n x)
      (Parameters.packets ok) ((le_max_right ..).trans (Limits.wide ..))
      (p.sound n (p.cap n x y) x y) b)
    (Relay.binding (p.routing n (p.cap n x y) x y) y b)).mono ?_ ?_
  · apply losses ok
    have := p.wires n x y
    rw [width,Peripherals.width_eq]
    omega
  · rintro z ⟨semantic,links⟩ a pass
    exact semantic _ (links a pass)

def family : Family execution where
  task := p.instanceAt
  assignment := p.assignment
  realize := p.honestAt
  bound := p.binding
  capacity := Limits.cap_poly p.widthPoly' p.gatesPoly
  height := Limits.small
  cols := p.widthPoly'
  slots := Limits.small.add (.const 1)

def argument := p.family.argument p.family.simulation

theorem algebra : Algebra execution p.argument := p.family.algebra _

theorem privateView : Private execution p.argument := by
  apply p.family.privateView
  · exact fun n x _ => Limits.masked n x
  · obtain ⟨d,h⟩ := Limits.padded
    exact ⟨d,fun n x _ => h n x⟩

theorem secure (programs : Programs execution p.argument) : Secure (system execution p.argument) :=
  Universal.secure execution p.argument p.algebra p.privateView programs

end Processor
end Uxn.ZK.Proof.Universal
