import ZKVM.Proof.Seed.Blocks
import ZKVM.Proof.Universal.Scale.Finish

/-! For a grid that fits one tile, cache child digests and folded symbols.
Every leaf payload is regenerated on opening from the cached columns.
The service itself remembers no requests. -/
namespace Uxn.ZK.Proof.Seed.Resident
open Universal RO Protocol Proximity

variable (H : Blocks)

@[noinline] private def opening (rows : Merkle.Index 0 → Bits) (_ : Merkle.Index 0) :
    Merkle.Path 0 := .leaf (rows Fin.elim0)

private def build (n id : Nat) : (h : Nat) → (Merkle.Index h → Bits) → Merkle.Tree h
  | 0, rows =>
    ⟨H.batch n (Merkle.frame n id (.leaf (rows Fin.elim0))),opening rows⟩
  | h+1, rows =>
    let l := build n id h (Merkle.subtree rows false)
    let r := build n id h (Merkle.subtree rows true)
    Merkle.parent l r (H.batch n (Merkle.frame n id (.branch l.root r.root)))

private theorem resolve_build (n id h : Nat) (rows : Merkle.Index h → Bits) :
    Resolves H.bit (Merkle.build n id h rows) (build H n id h rows) := by
  induction h with
  | zero =>
    rw [Merkle.build]
    apply (H.resolve n (Merkle.frame n id (.leaf (rows Fin.elim0)))).bind
    exact Resolves.pure H.bit _
  | succ h ih =>
    rw [Merkle.build,build]
    apply (ih (Merkle.subtree rows false)).bind
    apply (ih (Merkle.subtree rows true)).bind
    apply (H.resolve n (Merkle.frame n id (.branch
      (build H n id h (Merkle.subtree rows false)).root
      (build H n id h (Merkle.subtree rows true)).root))).bind
    exact Resolves.pure H.bit _

def send (n : Nat) (older : List Layer) (d : Draft) : Layer :=
  let t := build H (3*n) d.id d.height d.rows
  let c : Commit := ⟨d.data,t.root,d.extra⟩
  ⟨d.height,d.id,t,d.data,d.extra,
    H.batch (c.width n) (Protocol.frame n c (older.map Layer.message))⟩

theorem resolve_send (n : Nat) (older : List Layer) (d : Draft) :
    Resolves H.bit (Protocol.send n older d) (send H n older d) := by
  unfold Protocol.send
  apply (resolve_build H (3*n) d.id d.height d.rows).bind
  let c : Commit := ⟨d.data,(build H (3*n) d.id d.height d.rows).root,d.extra⟩
  apply (H.resolve (c.width n) (Protocol.frame n c (older.map Layer.message))).bind
  exact Resolves.pure H.bit _

variable {f : Binary} {n p h : Nat} (a : Fri.Plan f n p h)

def emit : ∀ j ≤ h, List Layer → (Fri.Point j → f.K) → Proximity.Batch
  | 0, _, older, w =>
    ⟨send H n older (Fri.terminalWord f n h older.length w),older⟩
  | j+1, le, older, w =>
    let l := send H n older (Fri.draft f n h older.length (j+1) w)
    emit j (Nat.le_of_succ_le le) (l::older)
      (Fri.buffer ((a.domain.project j le).reduce w (Fri.read f l.reply)))

theorem resolve_emit (j : Nat) (le : j ≤ h) (older : List Layer) (w : Fri.Point j → f.K) :
    Resolves H.bit (a.emit j le older w) (emit H a j le older w) := by
  induction j generalizing older with
  | zero =>
    rw [Fri.Plan.emit,Fri.Plan.emitWith,emit]
    apply (resolve_send H n older (Fri.terminalWord f n h older.length w)).bind
    exact Resolves.pure H.bit _
  | succ j ih =>
    rw [Fri.Plan.emit,Fri.Plan.emitWith,emit]
    apply (resolve_send H n older (Fri.draft f n h older.length (j+1) w)).bind
    exact ih _ _ _

/-- Keep each requested path delayed until its packet is encoded. -/
def bundle (older : List Layer) (w : Fri.Point h → f.K) : Codec.Bundle :=
  let z := emit H a h le_rfl older w
  Scale.close z.all ((a.requests z.messages z.final.reply).filterMap (Address.pick z.all))

theorem resolve_bundle (older : List Layer) (w : Fri.Point h → f.K) :
    Resolves H.bit (a.prove older w) (bundle H a older w).expand := by
  simp only [Fri.Plan.prove,bundle,Scale.close_eq]
  apply (resolve_emit H a h le_rfl older w).bind
  exact Resolves.pure H.bit _

end Uxn.ZK.Proof.Seed.Resident
