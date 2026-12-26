import ZKVM.Proof.TreeMachine.Events
import ZKVM.Proof.Size.Tree

/-!
Retain just one candidate path per pending subtree. The target address
determines which child path survives a merge.
-/
namespace Uxn.ZK.Proof.Traversal
open Compiler RO.Merkle

abbrev Stack := List (Bits × Bits)

def dump : Stack → Bits
  | [] => []
  | (d,p)::s => pair (pair d p) (dump s)

def top (s : Stack) := s.head?.getD ([],[])

def bit (x : Bits) := x.head?.getD false

def node (s : Stack) (x : Bits) : Node :=
  if bit x then .branch (top s.tail).1 (top s).1 else .leaf x.tail

def path (s : Stack) (x : Bits) : Bits :=
  if bit x then
    if bit x.tail then Serial.Form.chunk.put (top s.tail).1 ++ (top s).2
    else Serial.Form.chunk.put (top s).1 ++ (top s.tail).2
  else Serial.Form.chunk.put x.tail

def rest (s : Stack) (x : Bits) := if bit x then s.tail.tail else s

def step (n id : Nat) (z : Stack × Oracle) (x : Bits) : Stack × Oracle :=
  let r := RO.Merkle.hash n id (node z.1 x) z.2
  ((r.1,path z.1 x) :: rest z.1 x,r.2)

variable {h : Nat}

def keep (t : Index h) (a : Tree h × Oracle) (s : Stack) : Stack × Oracle :=
  ((a.1.root,(Serial.path h).put (a.1.path t))::s,a.2)

theorem run (n id : Nat) (v : Index h → Bits) (t : Index h) (s : Stack) (g : Oracle) :
    (events v t).foldl (step n id) (s,g) = keep t (build n id h v g) s := by
  induction h generalizing s g with
  | zero => rfl
  | succ h ih =>
    rw [events,List.foldl_append,ih,List.foldl_append,ih]
    let a := build n id h (subtree v false) g
    let b := build n id h (subtree v true) a.2
    rw [build]
    let c := RO.Merkle.hash n id (.branch a.1.root b.1.root) b.2
    change step n id (keep (down t) b (keep (down t) a s).1) (merge (t 0)) =
      keep t (parent a.1 b.1 c.1,c.2) s
    dsimp only [step,keep,parent]
    cases t 0 <;> rfl

end Uxn.ZK.Proof.Traversal
