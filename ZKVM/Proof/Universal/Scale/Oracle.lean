import ZKVM.Proof.Universal.Streaming.Reindex
import ZKVM.Proof.Universal.Codec.Types

/-! Oracle operations used by the large-memory evaluator. State must
denote an exact history, including tapes with repeats and arbitrary
initial tables. The implementation can keep replies in compact form. -/
namespace Uxn.ZK.Proof.Universal.Scale
open RO Protocol Streaming

structure Store (S : Type) where
  oracle : S → Oracle
  start : Oracle → S
  start_eq : ∀ g, oracle (start g) = g
  read : Nat → Journal.Frame → StateM S Bits
  read_eq : ∀ n a s, let z := read n a s
                     (z.1,oracle z.2) = Block.digest n (a.get ()) (oracle s)
  refresh : (s : S) → List (Answered (oracle s).table) → S
  refresh_eq : ∀ s xs, oracle (refresh s xs) = oracle s

variable {S α β : Type} (db : Store S)

abbrev Same (f : StateM S α) (g : Read α) := Refines db.oracle f g

theorem result (x : α) : Same db (pure x) (pure x) := fun _ => rfl

def digest (n : Nat) (bs : Bits) := db.read n (Journal.frame fun _ => bs)

theorem digest_eq (n : Nat) (bs : Bits) : Same db (digest db n bs) (Block.digest n bs) :=
  db.read_eq _ _

theorem then_eq (a : StateM S α) (f : α → StateM S β) (s : S) :
    (a >>= f) s = f (a s).1 (a s).2 := rfl

theorem pure_eq (a : α) (s : S) : (pure a : StateM S α) s = (a,s) := rfl

/-- One byte per bit of digest. Expanded lists are transient. -/
def shrink (bs : Bits) : ByteArray :=
  ⟨bs.toArray.map fun b => if b then 1 else 0⟩

def expand (v : ByteArray) : Bits := v.data.toList.map (· == 1)

@[simp] theorem expand_shrink (bs : Bits) : expand (shrink bs) = bs := by
  have eq : (fun b : Bool => ((if b then 1 else 0 : UInt8) == 1)) = id := by
    funext b; cases b <;> rfl
  simp only [expand,shrink,Array.toList_map,List.map_map,Function.comp_def,eq,
    List.map_id]

/-- The thunk in a branch key keeps only compact digests. -/
@[noinline] def branch (n id : Nat) (a b : ByteArray) : Journal.Frame :=
  Journal.frame fun _ => Merkle.frame n id (.branch (expand a) (expand b))

end Uxn.ZK.Proof.Universal.Scale
