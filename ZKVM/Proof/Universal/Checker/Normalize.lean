import ZKVM.Proof.Universal.Checker.Dispatch
import ZKVM.Proof.Universal.WireLaw

/-!
Split packet availability from value computations. The same lookup
fills the three current cells and each translated auxiliary row. Defaults
enter the arithmetic only under a separate presence test.
-/
namespace Uxn.ZK.Proof.Universal.Checker
open Proximity Geometry Protocol
open private Fri.covered_of_map from ZKVM.Proof.Universal.Fri.Test
open private Circuit.shifted_rows from ZKVM.Proof.Universal.WireLaw

variable {n c h k l s : Nat}

abbrev Fetch (h : Nat) := Nat → Point h → Option Bits

def payload (ps : List Packet) : Fetch h :=
  fun j x => lookup (ps.map Packet.answer) (h+1+1+j) x

def field (a : Fetch h) (j : Nat) (x : Point h) : Bits := (a j x).getD []

def pair (a : Fetch h) (x : Point h) := (a 2 x).isSome && (a 1 x).isSome

def tags (n c h k l s : Nat) (base aux proof : Message) :=
  base.commit.extra == scalarExtra n c h && aux.commit.extra == scalarExtra n c h &&
  proof.commit.extra == mixExtra n c h (k+l) s

def mixed (c h k l s : Nat) (a : Fetch h) (x : Point h) (proof : Message) :=
  let f := FieldAt c h
  let t := field a 0 x
  let columns := Circuit.full f k l s (field a 2 x) (field a 1 x) t
  Circuit.blinder f s t + ∑ j, weight f proof.reply j * columns j

def row (c k l : Nat) (a : Fetch h) (x : Point h) :=
  Circuit.join (FieldAt c h) k l (field a 2 x) (field a 1 x)

def auxRow (c k l : Nat) (a : Fetch h) (x : Point h) :=
  Circuit.join (FieldAt c h) k l [] (field a 1 x)

def gate (v : Circuit n c h k l s) (a : Fetch h) (x : Point h) (base aux : Message) (j : Fin s) :=
  let f := FieldAt c h
  let d := grid c v.slots
  let t := d.publicPoint x
  let coeff := Circuit.readAt f (field a 0 x)
  decide (fold (f.read aux.reply) ((v.gates (f.read base.reply)).run j t
      (row c k l a x) (auxRow c k l a (d.shift j x))) =
    d.zero t * (coeff (j.val*2) - d.splitter t * coeff (j.val*2+1)))

def normalize (v : Circuit n c h k l s) (a : Fetch h) (x : Point h) (u : Scalar c h)
    (base aux proof : Message) :=
  tags n c h k l s base aux proof && pair a x && (a 0 x).isSome &&
    decide (mixed c h k l s a x proof = u) &&
    (List.finRange s).all (fun j => (a 1 ((grid c v.slots).shift j x)).isSome && gate v a x base aux j)

private def execute (xs : List Address) (get : Fri.Fetch) (p : List Bits → Bool) :=
  match xs.mapM get with | some ds => p ds | none => false

private theorem covered (xs : List Address) (get : Fri.Fetch) (p : List Bits → Bool) :
    execute xs get p = true ↔
      Fri.Covered get xs ∧ p (xs.map (fun a => (get a).getD [])) = true := by
  unfold execute
  have unique (ok : Fri.Covered get xs) :
      xs.mapM get = some (xs.map fun a => (get a).getD []) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp (ok _ (List.mem_cons_self ..))
      rw [List.mapM_cons,List.map_cons,hit,ih (fun a mem => ok _ (.tail _ mem))]
      rfl
  constructor
  · intro pass
    split at pass
    · next ds hit =>
      have ok := Fri.covered_of_map hit
      exact ⟨ok, Option.some.inj (hit.symm.trans (unique ok)) ▸ pass⟩
    · contradiction
  · rintro ⟨ok,yes⟩
    rw [unique ok]
    exact yes

theorem normalized (v : Circuit n c h k l s) (ps : List Packet)
    (x : Point h) (u : Scalar c h) (base aux proof : Message) :
    normalize v (payload ps) x u base aux proof =
      checkLocal v.plan [proof,aux,base] (Fri.openings (ps.map Packet.answer)) x u := by
  let get := Fri.openings (ps.map Packet.answer) ∘ Fri.shift (h+1+1)
  let a : Fetch h := payload ps
  let point := fun j => (grid c v.slots).shift j x
  have opened : (v.ask x).map (fun q => (get q).getD []) =
      field a 2 x :: field a 1 x :: field a 0 x ::
      List.ofFn (fun j => field a 1 (point j)) := by
    rw [Circuit.ask,List.map_cons,List.map_cons,List.map_cons,List.map_ofFn]
    rfl
  have haveAll : Fri.Covered get (v.ask x) ↔
      pair a x = true ∧ (a 0 x).isSome = true ∧ ∀ j, (a 1 (point j)).isSome = true := by
    simp only [Fri.Covered,Circuit.ask,List.forall_mem_cons,
      List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,pair,Bool.and_eq_true,and_assoc]
    rfl
  apply Bool.eq_iff_iff.mpr
  have eq : checkLocal v.plan [proof,aux,base] (Fri.openings (ps.map Packet.answer)) x u =
      execute (v.ask x) get (v.eval [proof,aux,base] x u) := by
    simp only [execute,checkLocal,Circuit.plan,get]
    cases (v.ask x).mapM (Fri.openings (ps.map Packet.answer) ∘ Fri.shift (h+1+1)) <;> rfl
  rw [eq,covered,haveAll,opened]
  simp only [normalize,tags,Circuit.eval,Circuit.evalRow,Circuit.shifted_rows,List.all_eq_true,
    List.mem_finRange,forall_const,Bool.and_eq_true,forall_and]
  constructor
  · rintro ⟨⟨⟨⟨ts,current⟩,mix⟩,sum⟩,other,regional⟩
    exact ⟨⟨current,mix,other⟩,ts,sum,regional⟩
  · rintro ⟨⟨current,mix,other⟩,ts,sum,regional⟩
    exact ⟨⟨⟨⟨ts,current⟩,mix⟩,sum⟩,other,regional⟩

end Uxn.ZK.Proof.Universal.Checker
