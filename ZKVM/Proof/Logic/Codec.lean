import ZKVM.Proof.Logic.Numbering
import ZKVM.Proof.Routing.Address

/-! Fixed-width encodings for the trace machine. Decoding is total
and recovers every encoded value, even when some bits are padding. -/
namespace Uxn.ZK.Proof.Logic
open Proximity

structure Codec (X I : Type) where
  bits : Numbering I
  encode : X → I → Bool
  decode : (I → Bool) → X
  roundtrip : Function.LeftInverse decode encode

namespace Codec
variable {X Y I J : Type}

def ofEquiv (p : Numbering I) (e : X ≃ (I → Bool)) : Codec X I where
  bits := p
  encode := e
  decode := e.symm
  roundtrip := e.symm_apply_apply

def change (c : Codec X I) (e : Y ≃ X) : Codec Y I where
  bits := c.bits
  encode y := c.encode (e y)
  decode w := e.symm (c.decode w)
  roundtrip y := (congrArg e.symm (c.roundtrip _)).trans (e.symm_apply_apply y)

def bit : Codec Bool Unit :=
  ofEquiv .unit ⟨fun b _ => b,fun w => w (),fun _ => rfl,fun _ => rfl⟩

def vector (d : Nat) : Codec (VectorBits d) (Fin d) := ofEquiv (.fin d) (Equiv.refl _)

def word (d : Nat) : Codec (BitVec d) (Fin d) :=
  (vector d).change ⟨fun x => (Routing.equiv d).symm x.toFin,
    fun w => BitVec.ofFin (Routing.equiv d w),
    fun x => congrArg BitVec.ofFin ((Routing.equiv d).apply_symm_apply x.toFin),
    fun w => (Routing.equiv d).symm_apply_apply w⟩

def byte : Codec UInt8 (Fin 8) :=
  (word 8).change ⟨UInt8.toBitVec,UInt8.ofBitVec,fun _ => rfl,fun _ => rfl⟩

def uint32 : Codec UInt32 (Fin 32) :=
  (word 32).change ⟨UInt32.toBitVec,UInt32.ofBitVec,fun _ => rfl,fun _ => rfl⟩

def pair (c : Codec X I) (d : Codec Y J) : Codec (X × Y) (I ⊕ J) where
  bits := c.bits.sum d.bits
  encode z := Sum.elim (c.encode z.1) (d.encode z.2)
  decode w := (c.decode (w ∘ Sum.inl),d.decode (w ∘ Sum.inr))
  roundtrip z := Prod.ext (c.roundtrip z.1) (d.roundtrip z.2)

def array (p : Numbering J) (c : Codec X I) : Codec (J → X) (J × I) where
  bits := p.prod c.bits
  encode x j := c.encode (x j.1) j.2
  decode w j := c.decode fun i => w (j,i)
  roundtrip x := funext fun j => c.roundtrip (x j)

def optional (c : Codec X I) : Codec (Option X) (Unit ⊕ I) where
  bits := Numbering.unit.sum c.bits
  encode x := Sum.elim (fun _ => x.isSome) (fun i => x.any fun a => c.encode a i)
  decode w := if w (.inl ()) then some (c.decode (w ∘ Sum.inr)) else none
  roundtrip x := by
    cases x with
    | none => rfl
    | some a => exact congrArg some (c.roundtrip a)

end Codec
end Uxn.ZK.Proof.Logic
