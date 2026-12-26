import ZKVM.Proof.SourceMachine.Producers

/-! The verifier can read a long public statement in each pass. Its
short data allowance covers the proof, security and logSteps. -/
namespace Uxn.ZK.Proof.Sources
open Compiler Compute Uxn.ZK.Proof.Stream Code

theorem stdin_size (xs : Stdin) : (bits xs).length = 9*xs.length+1 := by
  change (listBits octet xs).length = _
  simp only [listBits,List.length_append,nat_size,List.length_flatMap]
  have h : xs.map (fun a => (octet a).length) = List.replicate xs.length 8 := by
    simp [List.map_const']
  rw [h,List.sum_replicate_nat]
  omega

theorem array_size (x : ByteArray) : (bits x).length = 9*x.size+1 := by
  change (bits x.data.toList).length = _
  simpa using stdin_size x.data.toList

structure Verification where
  n : Nat
  input : PublicInput
  receipt : Receipt
  oracle : Oracle

namespace Verification

def output (i : Verification) := i.receipt.output
def proof (i : Verification) := i.receipt.proofBytes

def clock : Clock Verification where
  scale i := i.n + i.input.logSteps + i.proof.size
  span i := (bits (i.input,i.output)).length+1
  positive _ := Nat.succ_pos _

def source : Source Verification where
  toClock := clock
  data i := bits (i.n,i.input,i.receipt)
  fits := by
    refine ((Fits.span clock).add (Fits.small (((Poly.const 9).mul Poly.base).add
      (Poly.const 1)))).mono ?_
    intro i
    change (bits (i.n,i.input,i.output,i.proof)).length ≤ _
    simp only [clock,tuple_size,array_size,nat_size]
    omega

theorem parsed : Header source Verification.n Verification.input ∧
    Stream.Produces source (fun i => bits i.output) ∧
    Stream.Produces source (fun i => bits i.proof) := by
  have data := header (e := source) (n := Verification.n) (x := Verification.input)
    (s := fun i => bits (i.output,i.proof)) (Stream.Produces.data _)
    (Poly.base.mono (by intro i; change i.n ≤ i.n+i.input.logSteps+i.proof.size; omega))
    (Poly.base.mono (by
      intro i
      change i.input.logSteps ≤ i.n+i.input.logSteps+i.proof.size
      omega))
  have both := Parse.output.split (e := source) (x := output)
    (s := fun i => bits i.proof) data.2
  exact ⟨data.1,both.first,both.second⟩

theorem short : Poly source.scale (fun i => (bits i.proof).length) := by
  refine (((Poly.const 9).mul Poly.base).add (Poly.const 1)).mono ?_
  intro i
  rw [array_size]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left ..)) _

/-- Wrap an arbitrary decision on the public receipt. Preserve the
oracle state returned by its byte check. -/
theorem controller {verdict : Verification → Bool} {after : Verification → Oracle}
    (h : Calls source .readOnly Verification.oracle (fun i => [verdict i]) after) :
    ∃ p d, ∀ n x z g, Returns p .readOnly (bits (n,x,z)) (fun _ => false) g
      (verifierTime d n x z) (some [verdict ⟨n,x,z,g⟩],after ⟨n,x,z,g⟩) := by
  obtain ⟨p,t,cost,act⟩ := h
  have fits := ((Fits.left (Poly.const 7) source.fits).add (Fits.const 7)).add
    (cost.add (Fits.const 14))
  obtain ⟨d,cap⟩ := fits.degree
  refine ⟨(Routine.wrap.seq (p.seq Routine.unwrap)).run,d,fun n x z g => ?_⟩
  let i : Verification := ⟨n,x,z,g⟩
  have first := Moves.pure (.oracle .readOnly) g (Routine.wrapped (source.data i))
  have le := cap i
  rw [show source.scale i+2 = Logic.Processor.size n x + z.proofBytes.size by
    change n+x.logSteps+z.proofBytes.size+2 = n+x.logSteps+2+z.proofBytes.size
    omega] at le
  exact ⟨_,_,(first.seq (act i).unframe) (fun _ => false),le,rfl⟩

end Verification

end Uxn.ZK.Proof.Sources
