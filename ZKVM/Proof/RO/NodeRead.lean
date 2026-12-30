import ZKVM.Proof.RO.References
import ZKVM.Proof.RO.OraclePath

/-!
Read the node payload from an observed frame. For the probability
bound even a malformed key is allowed to predict two child digests
and a root named by a higher-level protocol.
-/
namespace Uxn.ZK.Proof.RO.Merkle
open private header from ZKVM.Proof.RO.NodeHash

private def splitNat (s : Bits) : Nat × Bits := ((s.takeWhile id).length,(s.dropWhile id).tail)

private theorem split_bits (n : Nat) (s : Bits) : splitNat (Code.bits n ++ s) = (n,s) := by
  change splitNat (List.replicate n true ++ [false] ++ s) = (n,s)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (fun p : Nat × Bits => (p.1+1,p.2)) ih

def Node.read (s : Bits) : Node :=
  match (splitNat (splitNat (s.drop header.length)).2).2 with
  | true :: rest =>
    let (n,xs) := splitNat rest
    .branch (xs.take n) (xs.drop n)
  | _ :: data => .leaf data
  | [] => .leaf []

theorem Node.read_frame (n id : Nat) (a : Node) : read (frame n id a) = a := by
  unfold frame read
  rw [List.append_assoc,List.append_assoc,List.drop_left,split_bits,split_bits]
  cases a with
  | leaf => rfl
  | branch l r =>
    simp only [encode,List.append_assoc,split_bits,List.take_left,List.drop_left]

def asCoins (d : Bits) : Coins := fun i => d[i]?.getD false

def references (root : Bits → Bits) : References 3 where
  names s := asCoins (root s) :: match Node.read s with
    | .leaf _ => []
    | .branch l r => [asCoins l,asCoins r]
  size s := by cases Node.read s <;> simp

variable {n id : Nat} {a : Node} {s d : Bits} {g : History}

theorem Recorded.answered (h : Recorded g n id a d) :
    Answered g (frame n id a) n (asCoins d) := by
  intro i hi
  rw [h.2 i hi,asCoins,List.getElem?_eq_getElem (hi.trans_eq h.1.symm)]
  rfl

theorem root_named (root : Bits → Bits) (s : Bits) :
    asCoins (root s) ∈ (references root).names s := .head _

theorem child_named (root : Bits → Bits) (n id : Nat) (side : Bool) (d sibling : Bits) :
    asCoins d ∈ (references root).names (frame n id (join side d sibling)) := by
  cases side <;> simp [references,join,Node.read_frame]

end Uxn.ZK.Proof.RO.Merkle
