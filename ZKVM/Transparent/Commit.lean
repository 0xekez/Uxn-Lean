import ZKVM.Transparent.NativeTiles
import ZKVM.Transparent.Crown

/-! Iterate across disjoint column intervals, preserving the original
row order, frame, salts, Merkle root and authentication paths. -/
namespace Uxn.ZK.Transparent.Tiles
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Streaming (Setup)
open Proof.Segmented (Columns)
open Proof.Additive (Label Table select localIndex)
open Proof.Segmented.Gates (distribute distribute_eq)
open private Compact.join Compact.join_eq from ZKVM.Transparent.Slices
open private Compact.store Compact.read Compact.read_store from ZKVM.Transparent.Tree
open Proof.Seed
open private Proof.Seed.Packed Proof.Seed.pack Proof.Seed.batch Proof.Seed.tagged
  from ZKVM.Proof.Seed.Family
open private Proof.Seed.Octets.start Proof.Seed.Octets.absorb Proof.Seed.Octets.absorb_eq
  Proof.Seed.Octets.finish Proof.Seed.Octets.finish_eq from ZKVM.Transparent.Feed

variable (n : Nat) {c h k : Nat} (p : Setup c h)

/-- The base commitment can consume an equivalent representation of
both transforms without changing its incremental hashing schedule. -/
structure Input (k : Nat) where
  data : Columns c h k
  step : (Label → Bool) → List (Fin k) → Buffers h → Buffers h
  correct : ∀ active js prior, step active js prior = NativeTiles.update active p data js prior

variable (x : Input p k)

def initial (h : Nat) : Buffers h :=
  let row := Vector.replicate (2^h) (Proof.Seed.Octets.start n)
  Table.build (fun _ => row)

variable (active : Label → Bool)

def absorb (a : Buffers h) (groups : List (List (Fin k))) :=
  groups.foldl (fun prior js => x.step active js prior) a

theorem absorb_eq (ok : 64*((FieldAt c h).width/64) = (FieldAt c h).width)
    (a : Buffers h) (groups : List (List (Fin k))) (i : Point h) (hit : active (select i)) :
    state (absorb p x active a groups) i =
      (part p x.data groups.flatten i).foldl Proof.Seed.pack (state a i) := by
  induction groups generalizing a with
  | nil => rfl
  | cons js groups ih =>
    rw [absorb,List.foldl_cons,← absorb,ih,x.correct,NativeTiles.update_eq,update_eq p x.data js ok active a i hit]
    simp only [part,List.flatten_cons,List.flatMap_append,List.foldl_append]

private theorem finish (small : 3*n ≤ 2^32) (data salt : Bits) :
    Proof.Seed.Octets.finish (data.foldl Proof.Seed.pack (Proof.Seed.Octets.start n))
      n ByteArray.empty salt =
    publicHash.batch (3*n) (Proof.RO.Merkle.frame (3*n) 0 (.leaf (data ++ salt))) := by
  have base := Proof.Seed.Octets.finish_eq n small ByteArray.empty (data ++ salt)
  have empty : Compact.unpack ByteArray.empty = [] := rfl
  simp only [Proof.Seed.Octets.finish,Proof.Seed.Octets.absorb_eq,empty,List.foldl_nil,
    List.nil_append,List.foldl_append] at base ⊢
  exact base

def batchSize (h : Nat) := max 1 (min 128 (1048576 / 2^h))

@[noinline] def hash : Buffers h :=
  absorb p x active (initial n h) (split (batchSize h-1) (List.finRange k))

theorem hash_eq (ok : 64*((FieldAt c h).width/64) = (FieldAt c h).width) (i : Point h)
    (hit : active (select i)) :
    state (hash n p x active) i =
      (part p x.data (List.finRange k) i).foldl Proof.Seed.pack (Proof.Seed.Octets.start n) := by
  rw [hash,absorb_eq p x active ok _ _ i hit,flatten]
  simp only [state,initial,Table.get_build,Vector.getElem_replicate]

variable (salt : Point h → Bits)

def close (a : Buffers h) (i : Point h) :=
  Scale.shrink (Proof.Seed.Octets.finish (state a i) n ByteArray.empty (salt i))

theorem close_eq (small : 3*n ≤ 2^32) (ok : 64*((FieldAt c h).width/64) = (FieldAt c h).width)
    (i : Point h) (hit : active (select i)) :
    close n salt (hash n p x active) i = Compact.leaf publicHash (3*n) 0 (Compact.payload p x.data salt i) := by
  rw [close,hash_eq n p x active ok i hit,finish n small]
  rfl

/-- Process at most sixteen disjoint sets of cosets. The same pair of
coefficient columns serves every active translate in a single pass. -/
def passes (h : Nat) := 2^min 4 (h-17)

theorem passes_le (h : Nat) : passes h ≤ 16 :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left ..)

private def number (h : Nat) (l : Label) : Fin (passes h) :=
  ⟨(Adjacent.index (h := 4) l).val % passes h,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private abbrev Images (h : Nat) := Table (Option (Vector (Nat × ByteArray) (2^h))) 4

@[noinline] private def chunk (j : Fin (passes h)) : Images h :=
  let use := fun l => number h l == j
  let a := hash n p x use
  Table.build fun b =>
    if use b then
      some (distribute 4 fun i : Fin (2^h) =>
        Compact.store (Scale.expand (close n salt a (Compact.join b (Adjacent.row h i)))))
    else none

private def find (data : Vector (Images h) (passes h)) (i : Point h) : ByteArray :=
  let b := select i
  match (data.get (number h b)).get b with
  | none => ByteArray.empty
  | some v => Scale.shrink (Compact.read (v.get (Adjacent.index (h := h) (localIndex i))))

private theorem find_eq (small : 3*n ≤ 2^32)
    (ok : 64*((FieldAt c h).width/64) = (FieldAt c h).width) :
    find (Vector.ofFn (chunk n p x salt)) = Compact.leaf publicHash (3*n) 0 ∘ Compact.payload p x.data salt := by
  funext i
  have get {A : Type} {m : Nat} (f : Fin m → A) (j : Fin m) : (Vector.ofFn f).get j = f j :=
    Vector.getElem_ofFn j.isLt
  simp only [find,get,chunk,Table.get_build,beq_self_eq_true,if_true,distribute_eq,
    Compact.read_store,Adjacent.row_index,Compact.join_eq]
  rw [close_eq n p x _ salt small ok i (by simp)]
  simp only [Function.comp_apply,Compact.leaf,Scale.expand_shrink]

def nodes : Compact.Nodes (h+4) :=
  if ok : 3*n ≤ 2^32 ∧ 64*((FieldAt c h).width/64) = (FieldAt c h).width then
    if passes h = 1 then
      Crown.nodes (n := 3*n) (id := 0) (close n salt (hash n p x (fun _ => true)))
        (Compact.payload p x.data salt) (funext fun i => close_eq n p x _ salt ok.1 ok.2 i rfl)
    else
      let chunks := Vector.ofFn (chunk n p x salt)
      Crown.nodes (n := 3*n) (id := 0) (find chunks) (Compact.payload p x.data salt)
        (find_eq n p x salt ok.1 ok.2)
  else Compact.nodes publicHash n p x.data salt (Octets.fast n)

theorem nodes_eq : nodes n p x salt = Compact.nodes publicHash n p x.data salt (Octets.fast n) := by
  unfold nodes
  split
  · next ok =>
    rw [Compact.nodes_eq]
    split
    · rw [Crown.nodes_eq]
      apply congrArg (Compact.collect publicHash (3*n) 0 (h+4))
      funext i
      exact close_eq n p x _ salt ok.1 ok.2 i rfl
    · dsimp only
      rw [Crown.nodes_eq,find_eq n p x salt ok.1 ok.2]
  · rfl

end Uxn.ZK.Transparent.Tiles
