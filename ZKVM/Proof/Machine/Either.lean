import ZKVM.Proof.Logic.Codec

/-! A tag selects one of the two arms. The encoder fills the unused
arm with zeros and the decoder ignores it. -/
namespace Uxn.ZK.Proof.Logic
variable {X Y I J : Type}

def Codec.either (c : Codec X I) (d : Codec Y J) : Codec (X ⊕ Y) (Unit ⊕ I ⊕ J) where
  bits := Numbering.unit.sum (c.bits.sum d.bits)
  encode
    | .inl x => Sum.elim (fun _ => false) (Sum.elim (c.encode x) fun _ => false)
    | .inr y => Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (d.encode y))
  decode w := if w (.inl ()) then .inr (d.decode fun j => w (.inr (.inr j)))
    else .inl (c.decode fun i => w (.inr (.inl i)))
  roundtrip z := by
    cases z with
    | inl x => exact congrArg Sum.inl (c.roundtrip x)
    | inr y => exact congrArg Sum.inr (d.roundtrip y)

end Uxn.ZK.Proof.Logic
