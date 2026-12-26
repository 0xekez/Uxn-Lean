import ZKVM.Proof.Universal.Checker.Grid
import ZKVM.Proof.FoldChecker.Cell

/-! A cell contains the scalar decoded from an opening when present.
The terminal scalar comes from a bounded prefix of the first message. -/
namespace Uxn.ZK.Proof.Universal.Checker
open Geometry Proximity Protocol Compute Decoding Checking Arithmetic

variable {I : Type} {u : Env I} {f : I → Binary} {c h j n k l s : I → Nat}
    {x : (i : I) → Fri.Point (j i)} {m : I → Commit} {ps : I → List Packet}
    {z : (i : I) → Scalar (c i) (h i)}

theorem readPacket (ready : Ready u f) (data : Catalog u packet.view ps) (idx : Count u j)
    (addr : Computes u (fun i => List.ofFn (x i))) :
    Cell u f (fun i => (Proximity.lookup ((ps i).map Packet.answer) (j i) (x i)).map
      (Fri.read (f i))) := by
  let bits := fun i => Proximity.lookup ((ps i).map Packet.answer) (j i) (x i)
  have out := Checking.lookup data idx addr
  have present : Bit u (fun i => (bits i).isSome) := out.flag
  have payload : Computes u (fun i => (bits i).getD []) := out.tail
  refine ⟨present.congr (fun i => by simp [bits]),?_⟩
  refine (Value.select present (Value.read ready.width payload) ready.zero).eq fun i => ?_
  change (if (bits i).isSome then Fri.read (f i) ((bits i).getD []) else 0) =
    ((bits i).map (Fri.read (f i))).getD 0
  cases bits i <;> rfl

theorem readCell (ready : Ready u f) (terminal : Value u f (fun i => Fri.read (f i) (m i).data))
    (data : Catalog u packet.view ps) (idx : Count u j)
    (addr : Computes u (fun i => List.ofFn (x i))) :
    Cell u f (fun i => cell (f i) (m i) (Fri.openings ((ps i).map Packet.answer)) (j i) (x i)) := by
  apply Cell.cases idx.zero
  · let test := fun i => (j i == 0) = true
    have a := Compute.Access.map u (Subtype.val (p := test))
    refine (Cell.some (terminal.pull a)).eq fun i => ?_
    rw [cell,if_pos (beq_iff_eq.mp i.property)]
  · let test := fun i => (j i == 0) = false
    have a := Compute.Access.map u (Subtype.val (p := test))
    refine (readPacket (j := fun i : Subtype test => j i.val) (x := fun i => x i.val) (ready.pull a) (data.pull a)
      (idx.pull a) (addr.pull a)).eq fun i => ?_
    have ne : j i.val ≠ 0 := by simpa [test] using i.property
    rw [cell,if_neg ne]
    rfl

theorem level (v : (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i))
    (pc : Count u c) (ph : Count u h)
    (terminal : Value u (fun i => FieldAt (c i) (h i))
      (fun i => Fri.read (FieldAt (c i) (h i)) (m i).data))
    (data : Catalog u packet.view ps) (idx : Count u j) (lt : ∀ i, j i < h i+1)
    (addr : Computes u (fun i => List.ofFn (x i)))
    (scalar : Value u (fun i => FieldAt (c i) (h i)) z) :
    Bit u (fun i => atLevel (v i).plan (m i) (Fri.openings ((ps i).map Packet.answer))
      (lt i) (x i) (z i)) := by
  have ready := Arithmetic.field pc (Count.const u 0) ph.succ.succ
  have fetch := fun b => readCell (m := m) ready terminal data idx.succ (address c lt addr b)
  have low := fetch false
  have high := fetch true
  have dest := readCell (m := m) ready terminal data idx addr
  have result := interpolate pc ph idx lt addr low.value high.value scalar
  have live := (low.live.binary high.live (· && ·)).binary dest.live (· && ·)
  exact live.binary (result.equal dest.value) (· && ·)

end Uxn.ZK.Proof.Universal.Checker
