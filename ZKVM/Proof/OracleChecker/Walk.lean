import ZKVM.Proof.DecoderMachine.Transcript

/-! Use the original path directions in reverse order. The leaf
and every internal node consume their own oracle reads. -/
namespace Uxn.ZK.Proof.Checking
open Compiler Compute Decoding Uxn.ZK.Proof.Stream Protocol RO.Merkle

def roll (n tree : Nat) : Nat → Bits → List Bits → RO.Read Bits
  | 0, _, ss => RO.Merkle.hash n tree (.leaf (ss.headD []))
  | h+1, x, ss => do
    let child ← roll n tree h x.tail ss.tail
    RO.Merkle.hash n tree (RO.Merkle.join (x.headD false) child (ss.headD []))

theorem roll_walk (n tree : Nat) {h : Nat} (x : Index h) (p : Path h) :
    roll n tree h (List.ofFn x) (parts p) = walk n tree x p := by
  induction p with
  | leaf => rfl
  | next p a ih =>
    rw [List.ofFn_succ,parts,roll,RO.Merkle.walk]
    simp only [List.tail_cons,List.headD_cons,ih]

theorem roll_size (n tree h : Nat) (x : Bits) (ss : List Bits) (g : Oracle) :
    (roll n tree h x ss g).1.length = n := by
  cases h
  · exact (RO.Block.observed ..).1
  · exact (RO.Block.observed ..).1

def ascend (n : Nat) (p : Packet) (g : Oracle) (j : Nat) :=
  roll n p.tree (p.height-j) ((List.ofFn p.index).drop j) ((parts p.path).drop j) g

theorem last (n : Nat) (p : Packet) (g : Oracle) :
    ascend n p g p.height = RO.Merkle.hash n p.tree (.leaf (((parts p.path).drop p.height).headD [])) g := by
  rw [ascend,Nat.sub_self,roll]

theorem next (n : Nat) (p : Packet) (g : Oracle) (j : Nat) (lt : j < p.height) :
    ascend n p g j =
      RO.Merkle.hash n p.tree (RO.Merkle.join ((List.ofFn p.index).drop j |>.headD false)
        (ascend n p g (j+1)).1 (((parts p.path).drop j).headD [])) (ascend n p g (j+1)).2 := by
  unfold ascend
  rw [show p.height - j = p.height - (j+1)+1 by omega,roll]
  simp only [List.tail_drop]
  rfl

theorem zero (n : Nat) (p : Packet) (g : Oracle) :
    ascend n p g 0 = walk n p.tree p.index p.path g := by
  simp only [ascend,Nat.sub_zero,List.drop_zero,roll_walk]

theorem child {h : Nat} (p : Path h) :
    ((parts p).drop h).headD [] = p.data := by
  induction p with
  | leaf => rfl
  | next p a ih => exact ih

variable {I : Type} {u : Env I} {p : I → Packet} {j : I → Nat}

theorem sibling (h : Opened u p) (idx : Count u j) (le : ∀ i, j i ≤ (p i).height) :
    Computes u (fun i => ((parts (p i).path).drop (j i)).headD []) := by
  have lt (i : I) : j i < (parts (p i).path).length := by rw [parts_length]; exact Nat.lt_succ_of_le (le i)
  refine (h.path.atIndex (fun i => ⟨j i,lt i⟩) idx).congr fun i => ?_
  simp [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (lt i)]

theorem leaf (h : Opened u p) : Computes u (fun i => (p i).path.data) :=
  (sibling h h.height (fun _ => le_rfl)).congr fun _ => child _

end Uxn.ZK.Proof.Checking
