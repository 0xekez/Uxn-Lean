import ZKVM.Proof.Serial.Transcript
import ZKVM.Proof.Protocol.Finish

/-! Opening lengths depend on the maximum leaf size and the height
of the tree. The root and every sibling come from an n-bit digest. -/
namespace Uxn.ZK.Proof.Size
open RO RO.Merkle Protocol

theorem tree (n id h d : Nat) (rows : Index h → Bits)
    (small : ∀ i, (rows i).length ≤ d) (g : Oracle) :
    let t := (build n id h rows g).1
    t.root.length = n ∧ ∀ i, Serial.short (t.path i) d n := by
  induction h generalizing g with
  | zero =>
    exact ⟨(recorded n id (.leaf (rows Fin.elim0)) g).1,fun _ => small _⟩
  | succ h ih =>
    let l := build n id h (subtree rows false) g
    let r := build n id h (subtree rows true) l.2
    have a := ih (subtree rows false) (fun _ => small _) g
    have b := ih (subtree rows true) (fun _ => small _) l.2
    let hash := Merkle.hash n id (.branch l.1.root r.1.root) r.2
    change (parent l.1 r.1 hash.1).root.length = n ∧ _
    refine ⟨(recorded n id (.branch l.1.root r.1.root) r.2).1,fun i => ?_⟩
    change Serial.short (parent l.1 r.1 hash.1 |>.path i) d n
    dsimp only [parent]
    split
    · exact ⟨a.1.le,b.2 _⟩
    · exact ⟨b.1.le,a.2 _⟩

structure Cap where
  id : Nat
  depth : Nat
  leaf : Nat
  data : Nat
  extra : Nat

namespace Cap
variable (c : Cap) (n : Nat) (label : Bits)

structure Fits (l : Layer) : Prop where
  id : l.id ≤ c.id
  height : l.height ≤ c.depth
  root : l.tree.root.length = 3*n
  path : ∀ i, Serial.short (l.tree.path i) c.leaf (3*n)
  data : (Serial.compact label l.data).length ≤ c.data
  extra : l.extra ≤ c.extra

theorem fits_send (ls : List Layer) (d : Draft) (g : Oracle)
    (id : d.id ≤ c.id) (depth : d.height ≤ c.depth)
    (rows : ∀ i, (d.rows i).length ≤ c.leaf)
    (data : (Serial.compact label d.data).length ≤ c.data) (extra : d.extra ≤ c.extra) :
    c.Fits n label (send n ls d g).1 := by
  have size := tree (3*n) d.id d.height c.leaf d.rows rows g
  exact ⟨id,depth,size.1,size.2,data,extra⟩

end Cap
end Uxn.ZK.Proof.Size
