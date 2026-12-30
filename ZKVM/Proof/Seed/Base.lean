import ZKVM.Proof.Oracles.Machines
import ZKVM.Proof.RO.Digest

/-!
A total response function determines a finite computation through finitely
many keys. Only those bindings need to be present in a reference table.
Neither other bindings nor the remaining tape can affect the result.
-/
namespace Uxn.ZK.Proof.Seed

variable {α β : Type}

def Matches (H : Bits → Bool) (p : Oracle → α) (a : α) : Prop :=
  ∃ keys : List Bits, ∀ g : Oracle,
    (∀ k ∈ keys, g.table.lookup k = some (H k)) → p g = a

def Resolves (H : Bits → Bool) (p : RO.Read α) (a : α) : Prop :=
  ∃ keys : List Bits, ∀ g : Oracle,
    (∀ k ∈ keys, g.table.lookup k = some (H k)) → p g = (a,g)

variable {H : Bits → Bool} {a b : α}

theorem lookup (H : Bits → Bool) (keys : List Bits) (k : Bits) (mem : k ∈ keys) :
    (keys.map fun j => (j,H j)).lookup k = some (H k) := by
  induction keys with
  | nil => contradiction
  | cons j js ih =>
    by_cases eq : k = j
    · simp [eq]
    · rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq]
      exact ih ((List.mem_cons.mp mem).resolve_left eq)

theorem Matches.unique {p : Oracle → α} (ha : Matches H p a) (hb : Matches H p b) : a = b := by
  obtain ⟨xs,hx⟩ := ha
  obtain ⟨ys,hy⟩ := hb
  let g : Oracle := ⟨fun _ => false,(xs ++ ys).map fun j => (j,H j)⟩
  exact (hx g fun k hk => lookup H _ k (List.mem_append_left _ hk)).symm.trans
    (hy g fun k hk => lookup H _ k (List.mem_append_right _ hk))

theorem Matches.map {p : Oracle → α} (ha : Matches H p a) (f : α → β) :
    Matches H (fun g => f (p g)) (f a) := by
  obtain ⟨keys,h⟩ := ha
  exact ⟨keys,fun g e => congrArg f (h g e)⟩

theorem Resolves.matches {p : RO.Read α} (ha : Resolves H p a) :
    Matches H (fun g => (p g).1) a := by
  obtain ⟨keys,h⟩ := ha
  exact ⟨keys,fun g e => congrArg Prod.fst (h g e)⟩

theorem Resolves.unique {p : RO.Read α} (ha : Resolves H p a) (hb : Resolves H p b) :
    a = b := ha.matches.unique hb.matches

theorem Resolves.bind {p : RO.Read α} {f : α → RO.Read β} {v : β}
    (ha : Resolves H p a) (hv : Resolves H (f a) v) : Resolves H (p >>= f) v := by
  obtain ⟨xs,hx⟩ := ha
  obtain ⟨ys,hy⟩ := hv
  refine ⟨xs ++ ys,fun g h => ?_⟩
  change f (p g).1 (p g).2 = _
  rw [hx g fun k hk => h k (List.mem_append_left _ hk)]
  exact hy g fun k hk => h k (List.mem_append_right _ hk)

theorem Resolves.pure (H : Bits → Bool) (a : α) : Resolves H (pure a) a :=
  ⟨[],fun _ _ => rfl⟩

theorem Resolves.bit (H : Bits → Bool) (k : Bits) : Resolves H (RO.bit k) (H k) := by
  exact ⟨[k],fun g h => by simp [RO.bit,Oracle.answer,h k (by simp)]⟩

theorem Resolves.map {p : RO.Read α} (ha : Resolves H p a) (f : α → β) :
    Resolves H (f <$> p) (f a) :=
  ha.bind (f := fun x => Pure.pure (f x)) (.pure H _)

theorem resolve_ask (H : Bits → Bool) (keys : List Bits) :
    Resolves H (RO.Batch.ask keys) (keys.map H) := by
  induction keys with
  | nil => exact .pure H []
  | cons k ks ih =>
    rw [RO.Batch.ask,List.map_cons]
    apply (Resolves.bit H k).bind
    apply ih.bind
    exact .pure H _

def digest (H : Bits → Bool) (n : Nat) (frame : Bits) : Bits :=
  List.ofFn fun i : Fin n => H (RO.key frame i.val)

theorem resolve_digest (H : Bits → Bool) (n : Nat) (frame : Bits) :
    Resolves H (RO.Block.digest n frame) (digest H n frame) := by
  have eq : (RO.Batch.requests frame 0 n).map H = digest H n frame := by
    apply List.ext_getElem
    · simp [RO.Batch.requests,digest]
    · intro i hi hj
      simp [RO.Batch.requests,digest]
  rw [← eq]
  exact resolve_ask H _

/-- Evaluate by projecting ordinary requests to their prescribed replies.
The correspondence with the reference oracle requires a read-only client. -/
def read (H : Bits → Bool) : Oracles.Tree α → α
  | .done x => x
  | .ask k _ next => read H (next (H k))

theorem resolve_tree (H : Bits → Bool) (t : Oracles.Tree α) (ro : t.ReadOnly) :
    Resolves H (t.run Oracles.reference) (read H t) := by
  induction ro with
  | done x => exact .pure H x
  | @ask k next _ ih =>
    exact (Resolves.bit H k).bind (f := fun b => (next b).run Oracles.reference) (ih (H k))

end Uxn.ZK.Proof.Seed
