import ZKVM.Proof.TreeMachine.Order
import ZKVM.Proof.RO.OracleTree

/-!
After each leaf, merge exactly those pending pairs whose right subtree
has just ended. Each merge carries the target bit for that level.
-/
namespace Uxn.ZK.Proof.Traversal
open RO.Merkle Proximity

def merge (b : Bool) : Bits := [true,b]

def mark (rest : List Bits) (p : Bool × Bool) : List Bits :=
  if p.1 then merge p.2 :: rest else []

def chunk (row x target : Bits) (rest : List Bits) :=
  (false::row) :: (x.zip target).foldl mark rest

def down {h : Nat} (x : Index (h+1)) : Index h := fun j => x j.succ

def events : {h : Nat} → (Index h → Bits) → Index h → List Bits
  | 0, v, _ => [false :: v Fin.elim0]
  | _+1, v, t => events (subtree v false) (down t) ++
      (events (subtree v true) (down t) ++ [merge (t 0)])

variable {h : Nat}

theorem expand (v : Index h → Bits) (t : Index h) (rest : List Bits) :
    (leaves h).flatMap (fun x => chunk (v x) (List.ofFn x) (List.ofFn t) rest) =
      events v t ++ rest := by
  induction h generalizing rest with
  | zero =>
    have eq : leaves 0 = [Fin.elim0] := by
      simp [leaves,Batch.order]
      funext j
      exact Fin.elim0 j
    simp [eq,chunk,events]
  | succ h ih =>
    have split (b : Bool) :
        ((leaves h).map (Cube.push b)).flatMap (fun x =>
          chunk (v x) (List.ofFn x) (List.ofFn t) rest) =
        events (subtree v b) (down t) ++ mark rest (b,t 0) := by
      rw [List.flatMap_map,← ih]
      apply congrArg (List.flatMap · (leaves h))
      funext x
      simp [chunk,List.ofFn_succ,Cube.push,subtree]
      rfl
    rw [children,List.flatMap_append,split,split]
    simp [mark,events]

theorem events_small (v : Index h → Bits) (t : Index h) (d : Nat)
    (small : ∀ x, (v x).length ≤ d) : ∀ x ∈ events v t, x.length ≤ d+2 := by
  induction h with
  | zero => simpa [events] using (show (v Fin.elim0).length + 1 ≤ d+2 by have := small Fin.elim0; omega)
  | succ h ih =>
    rw [events]
    intro x mem
    rcases List.mem_append.mp mem with l|r
    · exact ih _ _ (fun _ => small _) x l
    rcases List.mem_append.mp r with r|last
    · exact ih _ _ (fun _ => small _) x r
    rw [List.mem_singleton.mp last]
    simp [merge]

end Uxn.ZK.Proof.Traversal
