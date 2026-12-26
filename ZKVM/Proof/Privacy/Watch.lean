import ZKVM.Proof.Serial.Bytes
import ZKVM.Proof.Uniform.Advantage
import ZKVM.Proof.Uniform.Exchange
import ZKVM.Proof.Size.Polynomial

/-!
Restrict an observer to the input size guaranteed for both
experiments. It may keep its full state, coins and oracle access.
The cutoff only affects transcripts outside those experiments.
-/
namespace Uxn.ZK.Proof.Privacy
open Protocol Code

def header (n : Nat) (run : Run) (saved : ByteArray) := bits (n,run.input,saved) ++ bits run.output

def message (x : PublicInput) (y : PublicOutput) (out : Transcript × Oracle) :
    Option Bits × Oracle :=
  (some (bits y ++ bits (Serial.encode (statement (x,y)) out.1)),out.2)

variable (w : Cost.PPT) (coins : Coins) (header label : Bits) (cap : Nat)

def budget := (header.length + (9*cap+1) + 2) ^ w.degree

def observe (data : Bits) : RO.Read Bool := do
  return (← w.eval .readOnly data coins) == some [true]

def watch : View.Watch (budget w header cap) where
  see proof :=
    let data := header ++ bits (Serial.encode label proof)
    if data.length ≤ header.length + (9*cap+1) then observe w coins data else pure false
  bound proof := by
    dsimp only
    split
    · next le =>
      apply RO.Reads.weaken ((RO.Reads.ppt w _ coins).bind
        (g := fun x => pure (x == some [true])) (n := 0) (fun _ => .result _ _))
      exact Nat.pow_le_pow_left (Nat.add_le_add_right le _) _
    · exact .result _ _

end Uxn.ZK.Proof.Privacy
