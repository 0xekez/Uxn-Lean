import ZKVM.Proof.SignalMachine.Pad

/-! Stream the channel and byte of each public write in specification order. -/
namespace Uxn.ZK.Proof.Circuits
open Compute Uxn.ZK.Proof.Stream

theorem write_size (a : Host.Write) : (Code.writeBits a).length = 9 := by
  cases a <;> simp [Code.writeBits,Openings.byte,Serial.unpack]

def Writes {I : Type} (e : Source I) (w : I → List Host.Write) :=
  Stream.Produces e (fun i => pack (w i) Code.writeBits)

end Uxn.ZK.Proof.Circuits
