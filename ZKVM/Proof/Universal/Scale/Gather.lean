import ZKVM.Proof.Universal.Streaming.Opening

/-! Compute all openings of one column together. Unpack its two trees
once, keep the inverse images in native lanes and pack only the
requested coordinates. Each worker drops the images between columns. -/
namespace Uxn.ZK.Proof.Universal.Transform.WideColumn
open Proximity Geometry Streaming Wide
open Uxn.ZK.Proof.Additive (Table Label board select localIndex)
open private Column Column.one Column.pair read write WideColumn.inverse WideColumn.inverse_eq write_read
  from ZKVM.Proof.Universal.Wide.Transform

private abbrev RawField (i : Nat) := (Proximity.Binary.Packed.binary (Proximity.Binary.Packed.correct i)).K

private def get : {d : Nat} → Column d → VectorBits d → RawField 9
  | 0, Column.one x, _ => x.bits
  | _+1, Column.pair a b, i =>
    get (if i 0 then b else a) (Fin.tail (α := fun _ => Bool) i)

private theorem get_eq {d : Nat} (x : Column d) (i : VectorBits d) :
    get x i = (write x).get i := by
  induction x with
  | one => rfl
  | pair a b ih ig =>
    let tail := Fin.tail (α := fun _ => Bool) i
    change get (if i 0 then b else a) tail =
      Uxn.ZK.Proof.Additive.Table.get (if i 0 then write b else write a) tail
    by_cases e : i 0 = true
    · rw [if_pos e,if_pos e]
      exact ig tail
    · rw [if_neg e,if_neg e]
      exact ih tail

variable {d : Nat}

private structure Image (n m : Nat) where
  atIndex : Label → VectorBits m → RawField n

@[noinline] private def batch (p : Mix (RawField 9) d) (a b : Tree (RawField 9) d) :
    Image 9 d :=
  let l := read a
  let r := read b
  let images : Tree (Column d) 4 := Uxn.ZK.Proof.Additive.Table.build fun j =>
    let q := p.targets.get j
    WideColumn.inverse q.2 q.1 l r
  ⟨fun j i => get (images.get j) i⟩

private theorem batch_get (p : Mix (RawField 9) d) (a b : Tree (RawField 9) d) (j : Label) (i : VectorBits d) :
    (batch p a b).atIndex j i = (normalizedInverse (p.targets.get j).2 (p.targets.get j).1 a b).get i := by
  simp only [batch,Table.get_build,get_eq,WideColumn.inverse_eq,write_read]

private structure Gather (n : Nat) where
  run : {m : Nat} → Mix (RawField n) m → Tree (RawField n) m → Tree (RawField n) m → Image n m
  exactAt : ∀ {m} p a b j i, (run (m := m) p a b).atIndex j i =
    (normalizedInverse (p.targets.get j).2 (p.targets.get j).1 a b).get i

private def gather (n : Nat) : Gather n :=
  if e : n = 9 then e.symm ▸ (⟨batch,batch_get⟩ : Gather 9)
  else ⟨fun p a b => ⟨fun j i =>
    (normalizedInverse (p.targets.get j).2 (p.targets.get j).1 a b).get i⟩,fun _ _ _ _ _ => rfl⟩

variable {c h k : Nat} (p : Setup c h) (x : Coefficients c h k)

private def machine (c h : Nat) := gather ((Proximity.required c 0 (h+1+1)-1).log2+1)

@[noinline, nospecialize] private def retain (c h : Nat) (indices : Array (Point h))
    (image : Image ((Proximity.required c 0 (h+1+1)-1).log2+1) (Constraint.dim 0 (h+1))) :
    Vector (Scalar c h) indices.size :=
  Vector.ofFn fun i => image.atIndex (select indices[i.val]) (localIndex indices[i.val])

end Uxn.ZK.Proof.Universal.Transform.WideColumn
