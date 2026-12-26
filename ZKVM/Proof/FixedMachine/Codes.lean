import ZKVM.Proof.FixedMachine.Register
import ZKVM.Proof.Machine.State
import ZKVM.Proof.Global.Start

/-! Use the circuit's own bit order for local states. External
bytes, exit codes and writes retain their Code.bits order. -/
namespace Uxn.ZK.Proof.Register
open Logic Sources Code

def encoded {A B : Type} (c : Codec A B) : Register A where
  put x := List.ofFn fun j => c.encode x (c.bits.index.symm j)
  width := c.bits.size
  short _ := List.length_ofFn.le
  inj := by
    intro x y h
    have eq := List.ofFn_injective h
    apply c.roundtrip.injective
    funext j
    simpa only [Equiv.symm_apply_apply] using congrFun eq (c.bits.index j)

theorem array_inj {x y : ByteArray} (e : bits x = bits y) : x = y := by
  have h : Receipt.mk ⟨[],0⟩ x = Receipt.mk ⟨[],0⟩ y :=
    receipt_bits_injective (congrArg (bits (PublicOutput.mk [] 0) ++ ·) e)
  exact congrArg Receipt.proofBytes h

def rom : Register Interpreter.Stream.Rom where
  put x := bits x.val
  width := 9*0xff00+1
  short x := by rw [array_size]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ x.property) _
  inj _ _ h := Subtype.ext (array_inj h)

def byte : Register UInt8 where
  put := octet
  width := 8
  short b := (octet_size b).le
  inj := by
    intro x y h
    simp only [octet,Openings.byte,Serial.unpack] at h
    exact Codec.byte.roundtrip.injective (List.ofFn_injective h)

def token : Register (Option UInt8) where
  put := Sources.token
  width := 8
  short x := by cases x <;> simp [Sources.token]
  inj := by
    intro x y h
    have len := congrArg List.length h
    cases x <;> cases y <;> simp only [Sources.token,List.length_nil,octet_size] at len
    · rfl
    · contradiction
    · contradiction
    exact congrArg some (byte.inj h)

def write : Register Host.Write where
  put := writeBits
  width := 9
  short w := (Circuits.write_size w).le
  inj := by
    intro x y h
    cases x <;> cases y <;> simp only [writeBits,List.cons.injEq] at h
    · exact congrArg Host.Write.stdout (byte.inj h.2)
    · cases h.1
    · cases h.1
    exact congrArg Host.Write.stderr (byte.inj h.2)

def status : Register UInt32 where
  put := exit
  width := 32
  short c := (exit_size c).le
  inj := by
    intro x y h
    have eq : Receipt.mk ⟨[],x⟩ ByteArray.empty = Receipt.mk ⟨[],y⟩ ByteArray.empty :=
      receipt_bits_injective
        (congrArg (fun s => (writes [] ++ s) ++ bits ByteArray.empty) h)
    exact congrArg (fun r => r.output.exitCode) eq

def bit : Register Bool where
  put b := [b]
  width := 1
  short _ := le_rfl
  inj _ _ e := (List.cons.inj e).1

def cursor : Register Interpreter.Cursor :=
  encoded (Codec.frame.pair (Codec.bit.pair Codec.bit)).optional

def state : Register Global.State := encoded Codec.state

end Uxn.ZK.Proof.Register
