import ZKVM.Proof.Universal.Fri.Opening
import ZKVM.Proof.Proximity.System

/-!
Commit each scalar word once. An array stores the result of each fold
so reading a later symbol never re-evaluates earlier folds. After the
terminal message, open only the verifier's requested coordinates.
-/
namespace Uxn.ZK.Proof.Universal.Fri
open Proximity Protocol

variable {f : Binary} {n p h : Nat}

/-- An explicit result type keeps the table construction outside of
the lookup closure even after the compiler expands function arguments. -/
structure Cached (α : Type) (d : Nat) where
  get : VectorBits d → α

/-- Materialize a function on a binary cube once, in little-endian order. -/
@[noinline] def cache {α : Type} {d : Nat} (w : VectorBits d → α) : Cached α d :=
  let data := Vector.ofFn (fun k : Fin (2^d) => w (fun i => k.val.testBit i.val))
  ⟨fun i =>
    let k := BitVec.ofBoolListLE (List.ofFn i)
    data[k.toNat]'(by simpa only [List.length_ofFn] using k.isLt)⟩

@[macro_inline] def buffer {α : Type} {d : Nat} (w : VectorBits d → α) : VectorBits d → α :=
  (cache w).get

theorem buffer_eq {α : Type} {d : Nat} (w : VectorBits d → α) : buffer w = w := by
  funext i
  unfold buffer cache
  simp only [Vector.getElem_ofFn]
  apply congrArg w
  funext j
  change (BitVec.ofBoolListLE (List.ofFn i)).getLsbD j.val = i j
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,j.isLt]

def draft (f : Binary) (n h id j : Nat) (w : Point j → f.K) : Draft :=
  ⟨j+3,id,fun i => f.write (w i),[],FriSupport.foldExtra n 0 h⟩

def terminalWord (f : Binary) (n h id : Nat) (w : Point 0 → f.K) : Draft :=
  ⟨0,id,fun _ => [],f.write (w (fun _ => false)),FriSupport.extra n 0 h⟩

namespace Plan
variable (a : Plan f n p h)

/-- A fold depends on the oracle only through the reply to its layer.
Parameterizing that operation keeps the recursion identical for every store. -/
@[specialize] def emitWith {S : Type} (publish : List Layer → Draft → StateM S Layer) :
    ∀ j ≤ h, List Layer → (Point j → f.K) → StateM S Batch
  | 0, _, older, w => do
    let last ← publish older (terminalWord f n h older.length w)
    return ⟨last,older⟩
  | j+1, le, older, w => do
    let l ← publish older (draft f n h older.length (j+1) w)
    let next := (a.domain.project j le).reduce w (read f l.reply)
    emitWith publish j (Nat.le_of_succ_le le) (l::older) (cache next).get

abbrev emit := a.emitWith (send n)

def transcript (z : Batch) : Transcript :=
  finish z.all ((a.requests z.messages z.final.reply).filterMap (Address.pick z.all))

def prove (older : List Layer) (w : Point h → f.K) : RO.Read Transcript := do
  let z ← a.emit h (le_refl _) older w
  return a.transcript z

end Plan
end Uxn.ZK.Proof.Universal.Fri
