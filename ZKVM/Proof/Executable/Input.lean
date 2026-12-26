import ZKVM.Proof.Executable.Header
import ZKVM.Proof.Executable.Deadline
import ZKVM.Proof.SourceMachine.Verifier

/-! All prover inputs, including those which do not define a Run. -/
namespace Uxn.ZK.Proof.Executable
open Compiler Compiler.Routine Compute Sources Uxn.ZK.Proof.Stream Code
open Header (ticket parseTime ticket_length)

structure Request where
  n : Nat
  x : PublicInput
  w : Stdin

namespace Request

def data (i : Request) := bits (i.n,i.x,i.w,i.x.steps)
def tail (i : Request) := bits (i.w,i.x.steps)
def tag (i : Request) := ticket i.n i.x

theorem data_eq (i : Request) : i.data = bits (i.n,i.x) ++ i.tail := by
  change bits i.n ++ (bits i.x ++ i.tail) = (bits i.n ++ bits i.x) ++ i.tail
  rw [List.append_assoc]

def clock : Clock Request where
  scale i := i.n+i.x.logSteps
  span i := (bits (i.x,i.w)).length+i.x.steps+1
  positive _ := Nat.succ_pos _

def source : Source Request where
  toClock := clock
  data := data
  fits := by
    refine ((Fits.span clock).add (.small (Poly.base.add (Poly.const 1)))).mono ?_
    intro i
    simp only [clock,data,tuple_size,nat_size]
    omega

theorem tagSize : Poly clock.scale (fun i => i.tag.length) := by
  simp only [tag,ticket_length]
  exact Poly.base.add (Poly.const 2)

theorem tested : Flag source (fun i => (Interpreter.execute i.x i.w).isSome) := by
  have parsed := header (e := source) (n := Request.n) (x := Request.x) (s := tail)
    (Stream.Produces.data _) (Poly.base.mono (fun _ => Nat.le_add_right ..))
    (Poly.base.mono (fun _ => Nat.le_add_left ..))
  exact deadline parsed.1 ((Fits.span clock).mono (fun _ =>
    (Nat.le_add_left ..).trans (Nat.le_succ _)))
    (w := Request.w) (Parse.stdin.split (x := Request.w) (s := fun i => bits i.x.steps)
      parsed.2).first

def prepare (p : Routine Unit) :=
  (((wrap.seq copy).seq (p.splitAtEnd.seq first)).seq join).seq ((put false).onStacks swapWork)

def setupTime (b m suffix parse : Nat) :=
  7*m+7+(14*m+12) + (1+parse+(4*b+4+(10*b+9)) +
    (10*b+8+(8*b+8)+(3*suffix+3)+(8*b+8))) + (10*b+9) + 1

def setup (i : Request) := setupTime i.tag.length i.data.length i.tail.length (parseTime i.n i.x)

theorem prepared : Fits clock setup ∧ ∃ p, ∀ i : Request,
    (prepare p).Acts ⟨i.data,[],[]⟩ i.setup () ⟨frame (pair i.tag i.data),[],frame []⟩ := by
  obtain ⟨p,a,read⟩ := Header.parser
  constructor
  · have input : Fits clock (fun i => i.data.length) := source.fits
    have tailSize : Fits clock (fun i => i.tail.length) :=
      input.mono (fun i => by rw [data_eq,List.length_append]; omega)
    have cost : Fits clock (fun i => parseTime i.n i.x) :=
      (Fits.left (Poly.const a) (input.add (Fits.const 1))).mono fun i =>
        (read i.n i.x).1.trans (Nat.mul_le_mul_left _ (by rw [data_eq,List.length_append]; omega))
    have tagFit := Fits.small (c := clock) tagSize
    unfold setup setupTime
    with_reducible
      repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)
  · refine ⟨p,fun i => ?_⟩
    have keep := copied [] [] [] i.data
    have pass := ((read i.n i.x).2.split i.tail).seq (first_cost i.tag i.tail)
    rw [← data_eq] at pass
    have putTogether := joined [] [] [] i.tag i.data
    simp only [List.append_nil] at keep putTogether
    exact ((((wrapped i.data).seq keep).seq (pass _ _ _)).seq putTogether).seq
      ((put_bit [] [] (frame (pair i.tag i.data)) false).onStacks swapWork)

def blocks (i : Request) (d : Nat) := Timing.blocks i.tag.length i.data.length d

theorem enough (i : Request) (d : Nat) :
    clock.span i * (clock.scale i+2)^d ≤ (i.blocks d).count := by
  rw [blocks,Timing.amount]
  apply Nat.mul_le_mul
  · simp only [clock,Timing.width,data,tuple_size,nat_size]; omega
  · apply Nat.pow_le_pow_left
    simp only [tag,ticket_length,clock]
    omega

theorem volume (d : Nat) : Fits clock (fun i => (i.blocks d).count) := by
  simp only [blocks,Timing.amount,Timing.width]
  exact ((((Fits.left (Poly.const 2) (Fits.small tagSize)).add (Fits.const 1)).add
    source.fits).mul ((tagSize.add (Poly.const 1)).pow d))

theorem elapsed (d : Nat) : Fits clock (fun i => (i.blocks d).ticks) := by
  have input : Fits clock (fun i => i.data.length) := source.fits
  have tagFit := Fits.small (c := clock) tagSize
  induction d with
  | zero =>
    simp only [blocks,Timing.blocks,Timing.batch,Timing.wait,Timing.thenDo,Timing.scan,Timing.width]
    with_reducible
      repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)
  | succ d ih =>
    unfold blocks at ih
    have extra := ((Fits.const 2).add ih).mul tagSize
    simp only [blocks,Timing.blocks,Timing.thenDo,Timing.wait,Timing.reps_ticks,Timing.setup,
      Timing.width]
    with_reducible
      repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)

/-- Address the random tape without materializing the unary execution
budget or the private input encoding. -/
def position (i : Request) : Nat → Nat :=
  let b := i.n+i.x.logSteps+2
  let suffix := 9*i.w.length+1+(i.x.steps+1)
  let m := (bits (i.n,i.x)).length+suffix
  let start := setupTime b m suffix (parseTime i.n i.x)
  fun j => start + Timing.position b m j

theorem same {i : Request} {j d : Nat} (lt : j < (i.blocks d).count) :
    i.position j = i.setup + (i.blocks d).slot j := by
  have addr : i.position j = i.setup + Timing.position i.tag.length i.data.length j := by
    simp only [position,setup,data_eq,tag,ticket_length,List.length_append,tail,tuple_size,
        stdin_size,nat_size]
  exact addr.trans (congrArg _ (Timing.agrees (by simp [tag]) lt))

theorem distinct (i : Request) (d : Nat) :
    Function.Injective (fun j : Fin (i.blocks d).count => i.position j) := by
  intro u v h
  dsimp only at h
  rw [same u.isLt,same v.isLt] at h
  exact Fin.ext ((Timing.valid ..).distinct _ _ u.isLt v.isLt (Nat.add_left_cancel h))

end Request
end Uxn.ZK.Proof.Executable
