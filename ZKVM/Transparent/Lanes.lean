import ZKVM.Proof.Universal.Scale.EntropyWord
import ZKVM.Proof.Universal.EmitBytes

/-! Read an opened row in 64-bit lanes. A short or malformed row is
zero-extended exactly as in the public circuit's bit decoder. -/
namespace Uxn.ZK.Transparent.Lanes
open Proof.Universal Proof.Universal.Geometry
open private EmitBytes.byte EmitBytes.byte_eq from ZKVM.Proof.Universal.EmitBytes
open private Scale.byte from ZKVM.Proof.Universal.Scale.EntropyWord
open private Circuit.draw from ZKVM.Proof.Universal.Random

@[inline] private def octet (a : @& Array Bool) (p : Nat) :=
  EmitBytes.byte (a[p]?.getD false) (a[p+1]?.getD false)
    (a[p+2]?.getD false) (a[p+3]?.getD false)
    (a[p+4]?.getD false) (a[p+5]?.getD false)
    (a[p+6]?.getD false) (a[p+7]?.getD false)

private theorem bit (a : Array Bool) (p : Nat) (i : Fin 8) :
    (octet a p).toNat.testBit i.val = a[p+i.val]?.getD false := by
  rw [octet,EmitBytes.byte_eq]
  let xs := [a[p]?.getD false,a[p+1]?.getD false,a[p+2]?.getD false,a[p+3]?.getD false,
    a[p+4]?.getD false,a[p+5]?.getD false,a[p+6]?.getD false,a[p+7]?.getD false]
  change Proof.Logic.Codec.byte.encode (Proof.Serial.octet xs) i = _
  have same := congrFun ((Proof.Routing.equiv 8).symm_apply_apply (Proof.Serial.digits xs)) i
  refine same.trans ?_
  fin_cases i <;> rfl

private def pack (xs : Bits) : ByteArray :=
  let a := xs.toArray
  ⟨Array.ofFn fun j : Fin ((a.size+7)/8) => octet a (8*j.val)⟩

theorem tape (xs : Bits) (i : Nat) : Scale.tape (pack xs) i = xs[i]?.getD false := by
  have size : (pack xs).size = (xs.length+7)/8 := by simp [pack,ByteArray.size]
  rw [Scale.tape,Scale.byte]
  split
  · next inRange =>
    change ((pack xs).data[i/8]'inRange).toNat.testBit (i%8) = _
    unfold pack
    erw [Array.getElem_ofFn]
    exact (bit xs.toArray (8*(i/8)) ⟨i%8,by omega⟩).trans (by
      simp only [List.getElem?_toArray,show 8*(i/8)+i%8 = i from Nat.div_add_mod i 8])
  · next h =>
    rw [size] at h
    simp [List.getElem?_eq_none (show xs.length ≤ i by omega)]

variable (c h k : Nat) (xs : Bits)

@[noinline] def load : Vector (Scalar c h) k :=
  let data := pack xs
  Vector.ofFn fun j => Scale.scalar c h data j.val

theorem load_eq : load c h k xs = Circuit.load (FieldAt c h) k xs := by
  apply Vector.ext
  intro j lt
  simp only [load,Circuit.load,Vector.getElem_ofFn,Scale.scalar_eq,Circuit.wordDraw_eq,
    Circuit.draw,tape,List.getElem?_toArray]

def row (l : Nat) (a : Bits) :=
  let base := load c h k xs
  let aux := load c h l a
  Vector.ofFn (Fin.append base.get aux.get)

theorem row_eq (l : Nat) (a : Bits) :
    row c h k xs l a = Circuit.loadRow (FieldAt c h) k l xs a := by
  rw [row,load_eq,load_eq]
  rfl

end Uxn.ZK.Transparent.Lanes
