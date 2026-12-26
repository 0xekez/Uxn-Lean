import ZKVM.Proof.Serial.Form

/-! The public statement can be arbitrarily longer than the proof
budget. A one-bit tag indicates that a field has the statement as
its suffix. The verifier restores it before any oracle queries. -/
namespace Uxn.ZK.Proof.Serial
open Protocol

def compact (label x : Bits) :=
  let n := x.length - label.length
  if x.drop n == label then true :: x.take n else false :: x

def expand (label : Bits) : Bits → Bits
  | true :: x => x ++ label
  | false :: x => x
  | [] => []

theorem expand_compact (label x : Bits) : expand label (compact label x) = x := by
  dsimp only [compact]
  split
  · next eq =>
    rw [expand]
    exact (congrArg (x.take (x.length-label.length) ++ ·) (beq_iff_eq.mp eq).symm).trans
      (List.take_append_drop _ _)
  · rfl

theorem length_compact (label x : Bits) : (compact label x).length ≤ x.length + 1 := by
  dsimp only [compact]
  split <;> simp

@[simp] theorem compact_append (label x : Bits) : compact label (x ++ label) = true :: x := by
  simp [compact]

def commit (label : Bits) : Form Commit where
  put c := Form.nat.put c.extra ++ Form.data.put (compact label c.data) ++ Form.data.put c.root
  get xs := do
    let (extra,ys) ← Form.nat.get xs
    let (field,zs) ← Form.data.get ys
    let (root,rest) ← Form.data.get zs
    return (⟨expand label field,root,extra⟩,rest)
  read c rest := by
    simp [List.append_assoc,Form.read,expand_compact]

theorem length_commit (label : Bits) (c : Commit) :
    ((commit label).put c).length =
      c.extra + 2*(compact label c.data).length + 2*c.root.length + 3 := by
  simp only [commit,List.length_append,Form.length_nat,Form.length_data]
  omega

end Uxn.ZK.Proof.Serial
