import ZKVM.Transparent.OctetProduct

/-! Use eight native lanes throughout a CPU row. The decoding map back
to the field is a ring homomorphism, so the generic polynomial equations
apply to this representation as well. -/
namespace Uxn.ZK.Transparent.WireRing
open Proof.Universal.Wide Proof.Proximity.Binary

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev F := (Packed.binary (Packed.correct 9)).K
def decode (x : W512) : F := x.bits

theorem encode_decode (x : W512) : W512.ofBits (decode x) = x := by
  simp only [decode,W512.ofBits,W512.bits,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right,W256.ofBits,W256.bits,W128.ofBits,W128.bits]
  rfl

theorem decode_encode (x : F) : decode (W512.ofBits x) = x := W512.bits_ofBits _

private theorem add (x y : W512) : decode (x.xor y) = decode x + decode y :=
  W512.xor_eq ..

private theorem mul (x y : W512) : decode (x.mul y) = decode x * decode y := by
  change (x.mul y).bits = (Packed.ops 9).mul x.bits y.bits
  exact W512.mul_eq x y

private structure Model (K : Type) [CommRing K] where
  ring : CommRing W512
  hom : letI := ring; W512 →+* K

private def transport {K : Type} [CommRing K] (f : W512 → K) (g : K → W512)
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f)
    (plus : ∀ x y, f (x.xor y) = f x + f y)
    (times : ∀ x y, f (x.mul y) = f x * f y)
    (neg : ∀ x, f x = - f x) : Model K := by
  letI : Zero W512 := ⟨g 0⟩
  letI : One W512 := ⟨g 1⟩
  letI : Add W512 := ⟨W512.xor⟩
  letI : Sub W512 := ⟨W512.xor⟩
  letI : Neg W512 := ⟨id⟩
  letI : Mul W512 := ⟨W512.mul⟩
  letI : SMul ℕ W512 := ⟨fun n x => g (n • f x)⟩
  letI : SMul ℤ W512 := ⟨fun n x => g (n • f x)⟩
  letI : Pow W512 ℕ := ⟨fun x n => g (f x ^ n)⟩
  letI : NatCast W512 := ⟨fun n => g n⟩
  letI : IntCast W512 := ⟨fun n => g n⟩
  have sub (x y : W512) : f (x - y) = f x - f y := by
    rw [sub_eq_add_neg,← neg]
    exact plus x y
  letI op := Function.Injective.commRing f l.injective
    (r 0) (r 1) plus times neg sub (fun _ _ => r _) (fun _ _ => r _)
    (fun _ _ => r _) (fun _ => r _) (fun _ => r _)
  exact ⟨op,{ toFun := f, map_zero' := r 0, map_one' := r 1, map_add' := plus, map_mul' := times }⟩

private def model : Model F :=
  transport decode W512.ofBits encode_decode decode_encode add mul (fun _ => rfl)

scoped instance : CommRing W512 := model.ring

def hom : W512 →+* F := model.hom

theorem read (x : F) : hom (W512.ofBits x) = x := decode_encode x

end Uxn.ZK.Transparent.WireRing
