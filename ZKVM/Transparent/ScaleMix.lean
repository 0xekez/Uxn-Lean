import ZKVM.Transparent.OctetProduct
import ZKVM.Proof.Universal.Wide.Compress

/-! A challenge is shared by both coefficient vectors of a column.
For long vectors, prepare the linear map once per challenge. The
result of an accumulation remains a native field element. -/
namespace Uxn.ZK.Transparent.ScaleMix
open Proof.Universal Proof.Universal.Wide
open Proof.Universal.Streaming
open Proof.Proximity.Binary
open private NativeMix.Kernel NativeMix.Kernel.U NativeMix.Kernel.step
  NativeMix.Kernel.load NativeMix.Kernel.save NativeMix.Kernel.same
  NativeMix.Kernel.exactStep NativeMix.selectKernel from ZKVM.Proof.Universal.Wide.Compress

structure Kernel (K : Type) [Field K] where
  U : Type
  Plan : Type
  load : K → U
  save : U → K
  prepare : K → Plan
  step : Plan → U → K → U
  same : ∀ x, save (load x) = x
  exactStep : ∀ w a b, save (step (prepare w) a b) = save a + w*b

private def plain {K : Type} [Field K] (k : NativeMix.Kernel K) : Kernel K :=
  ⟨NativeMix.Kernel.U k,NativeMix.Kernel.U k,NativeMix.Kernel.load k,NativeMix.Kernel.save k,
    NativeMix.Kernel.load k,NativeMix.Kernel.step k,NativeMix.Kernel.same k,
    NativeMix.Kernel.exactStep k⟩

private abbrev F (i : Nat) := (Packed.binary (Packed.correct i)).K

private theorem input (x : F 9) : OctetProduct.value (W512.ofBits x) = x := W512.bits_ofBits _

set_option maxRecDepth 4096 in
private def tabulated : Kernel (F 9) where
  U := W512
  Plan := OctetProduct.Map
  load := W512.ofBits
  save := OctetProduct.value
  prepare w := OctetProduct.build (W512.ofBits w)
  step t a b := a.xor (OctetProduct.apply t (W512.ofBits b))
  same := input
  exactStep w a b := by
    have add (x y : W512) : OctetProduct.value (x.xor y) =
        OctetProduct.value x + OctetProduct.value y := W512.xor_eq ..
    rw [add,OctetProduct.apply_eq,input,input]

def select (i h : Nat) : Kernel (F i) :=
  if eq : i = 9 ∧ 16 ≤ h then eq.1.symm ▸ tabulated
  else plain (NativeMix.selectKernel i)

end Uxn.ZK.Transparent.ScaleMix
