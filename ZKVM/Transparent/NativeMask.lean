import ZKVM.Transparent.Draw
import ZKVM.Transparent.NativeTiles
import ZKVM.Transparent.Shifted

/-! Evaluate a shifted band directly from the output of the seed XOF.
The input tree of 512-bit masks remains in native lanes throughout the
two transforms. The same operation handles a partial or unaligned band. -/
namespace Uxn.ZK.Transparent.NativeMask
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Transform
open Proof.Universal.Circuit (PrivateRows materializeColumn)
open Proof.Additive (Label Table)
open Prune (Field)
open private WideColumn.Column WideColumn.Column.one WideColumn.Column.pair
  WideColumn.read WideColumn.write from ZKVM.Proof.Universal.Wide.Transform
open private NativeTiles.recover from ZKVM.Transparent.NativeTiles
open private Subcube.region Subcube.full from ZKVM.Transparent.Subcube

variable {d c h k : Nat}

private def project (t : Nat) (x : WideColumn.Column d) : Tree (Field t) d :=
  Table.build fun i => ((WideColumn.write x).get i).setWidth (Proof.Proximity.Binary.tower t).width

private theorem read_write (x : WideColumn.Column d) : WideColumn.read (WideColumn.write x) = x := by
  induction x with
  | one u =>
    change WideColumn.Column.one (Wide.W512.ofBits u.bits) = WideColumn.Column.one u
    rw [Wide.W512.unpack_eq,NativeTiles.recover]
  | pair a b l r =>
    change WideColumn.Column.pair (WideColumn.read (WideColumn.write a)) (WideColumn.read (WideColumn.write b)) = _
    rw [l,r]

private theorem identity (x : WideColumn.Column d) : project 9 x = WideColumn.write x := by
  apply Transform.ext
  intro i
  erw [project,Table.get_build]
  exact BitVec.setWidth_eq _

variable (t : Nat) (p : Mix (Field t) d) (l : Label) (a : Tree (Field t) d)
  (x : WideColumn.Column d) (start len : Nat)

def band : Vector (Field t) len :=
  if ht : t = 9 then by
    subst t
    exact if h : len.log2 ≤ d ∧ 2^len.log2 = len ∧ 2^len.log2*(start/len) = start then
      (Subcube.nativeRegion p l (start/len) len.log2 h.1 a x).cast h.2.1
    else Subcube.full 9 p l a (WideColumn.write x) start len
  else Subcube.full t p l a (project t x) start len

theorem band_eq :
    band t p l a x start len = Subcube.band t p l a (project t x) start len := by
  unfold band Subcube.band
  split
  · subst t
    simp only [identity,Subcube.region,read_write]
  · rfl

variable (width : Nat) (key : Bits) (setup : Streaming.Setup c h) (trace : PrivateRows c h k)
  (z : Scalar c h)

def read : Panels.Reader c h k :=
  if (FieldAt c h).width = 512 then fun j a len _ =>
    band ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1) setup
      (Streaming.target z) (materializeColumn (trace j)) (Draw.column width key j.val h) a len
  else Shifted.read setup trace (fun j => Expanded.column width key c h j.val) z

theorem read_eq :
    read width key setup trace z =
      Shifted.read setup trace (fun j => Expanded.column width key c h j.val) z := by
  unfold read
  by_cases w : (FieldAt c h).width = 512
  · erw [if_pos w]
    funext j a len le
    have same : project ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1)
        (Draw.column width key j.val h) = Expanded.column width key c h j.val := by
      apply Transform.ext
      intro i
      erw [project,Table.get_build]
      exact Draw.column_eq width key _ c h w i
    erw [band_eq,same]
    rfl
  · erw [if_neg w]

end Uxn.ZK.Transparent.NativeMask
