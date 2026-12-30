import ZKVM.Transparent.Bank
import ZKVM.Transparent.NativeMask
import ZKVM.Transparent.Projection

/-! The same private polynomial participates in the commitment,
both shifted cosets, the mix and the final openings. Retain as many
of its coefficients as the auxiliary budget allows. -/
namespace Uxn.ZK.Transparent.Spectrum
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Transform
open Proof.Universal.Circuit (PrivateRows materializeColumn)
open Prune (Field)
open private Uxn.ZK.Transparent.Spectrum.cost from ZKVM.Transparent.Bank
open private WideColumn.Column WideColumn.read WideColumn.write WideColumn.forward
  WideColumn.forward_eq WideColumn.write_read from ZKVM.Proof.Universal.Wide.Transform
open private NativeMask.read_write from ZKVM.Transparent.NativeMask

variable {c h k : Nat} (p : Streaming.Setup c h) (w : PrivateRows c h k)

def left (j : Fin k) : Cells c h :=
  wordForward p.left (materializeColumn (w j))

def budget := 2^30

@[noinline] def prepare : Vector Entry k :=
  if 16 ≤ h ∧ h ≤ 19 ∧ (FieldAt c h).width = 512 then
    bank (w := (FieldAt c h).width) (left p w) budget
  else Vector.replicate k none

theorem prepare_size : payloadBytes (prepare p w) ≤ budget := by
  unfold prepare
  split
  · apply capacity
  · simp [payloadBytes,Uxn.ZK.Transparent.Spectrum.cost]

def cached (v : Vector Entry k) : Fin k → Cells c h :=
  access (w := (FieldAt c h).width) (left p w) v

@[simp] theorem cached_prepare : cached p w (prepare p w) = left p w := by
  unfold cached prepare
  split
  · exact access_bank ..
  · funext j
    simp only [access,Vector.getElem_replicate,read]
    rfl

variable (t : Nat) (mix : Mix (Field t) h) (l : Proof.Additive.Label)
  (a : Unit → Tree (Field t) h) (x : WideColumn.Column h) (start len : Nat)

private def band (stored : Unit → Tree (Field t) h) : Vector (Field t) len :=
  if ht : t = 9 then by
    subst t
    exact if b : len.log2 ≤ h ∧ 2^len.log2 = len ∧ 2^len.log2*(start/len) = start then
      (Projection.band mix l (start/len) len.log2 b.1 (stored ()) x).cast b.2.1
    else NativeMask.band 9 mix l (a ()) x start len
  else NativeMask.band t mix l (a ()) x start len

private theorem band_eq :
    band t mix l a x start len (fun _ => normalizedForward mix.left (a ())) =
      NativeMask.band t mix l (a ()) x start len := by
  unfold band
  split
  · subst t
    dsimp only
    split
    · next b =>
      have eq := WideColumn.forward_eq mix.left (WideColumn.read (a ()))
      rw [WideColumn.write_read] at eq
      rw [Projection.band_eq,← eq,NativeMask.read_write,NativeMask.band,dif_pos rfl]
      simp only [dif_pos b,Subcube.nativeRegion]
    · rfl
  · rfl

variable (width : Nat) (key : Bits) (z : Scalar c h)

private def aligned (v : Vector Entry k) : Panels.Reader c h k :=
  if (FieldAt c h).width = 512 then fun j a len _ =>
    band ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1) p
      (Streaming.target z) (fun _ => materializeColumn (w j)) (Draw.column width key j.val h)
      a len (fun _ => cached p w v j)
  else NativeMask.read width key p w z

private theorem aligned_eq :
    aligned p w width key z (prepare p w) = NativeMask.read width key p w z := by
  unfold aligned
  by_cases fit : (FieldAt c h).width = 512
  · erw [if_pos fit,NativeMask.read,if_pos fit]
    funext j a len _
    rw [cached_prepare]
    simp only [left,wordForward_eq]
    exact band_eq ..
  · erw [if_neg fit]

/-- On a miss keep the witness in native lanes across the two transforms. -/
def shifted (v : Vector Entry k) : Panels.Reader c h k :=
  fun j => if v[j.val].isSome then aligned p w width key z v j
    else NativeMask.read width key p w z j

theorem shifted_eq :
    shifted p w width key z (prepare p w) =
      Shifted.read p w (fun j => Expanded.column width key c h j.val) z := by
  rw [← NativeMask.read_eq]
  funext j
  unfold shifted
  erw [aligned_eq,ite_self]

end Uxn.ZK.Transparent.Spectrum
