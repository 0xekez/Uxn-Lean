import ZKVM.Transparent.Tiles

/-! The final openings need only a few coordinates on each coset.
At a split, both recursive results are needed at the tails of the same
coordinates. Cache the corresponding twiddles across columns. Switch to
the full native transform once there are at most as many remaining
entries as requested positions. No row outside that small subtree has
to be materialized to answer the requests. -/
namespace Uxn.ZK.Transparent.Prune
open Proof.Universal
open Proof.Universal.Transform
open Proof.Universal.Wide
open Proof.Proximity (VectorBits)
open Proof.Additive (Table)
open Proof.Additive.Entropy (number)
open private WideColumn.Column WideColumn.Column.one WideColumn.Column.pair
  WideColumn.read WideColumn.write WideColumn.mix WideColumn.mix_eq
  WideColumn.inverse WideColumn.inverse_eq WideColumn.write_read
  from ZKVM.Proof.Universal.Wide.Transform
open private both both_get combine from ZKVM.Proof.Universal.Normalized

abbrev Field (i : Nat) :=
  (Proof.Proximity.Binary.Packed.binary (Proof.Proximity.Binary.Packed.correct i)).K

variable {m d : Nat}

private def atNumber : {d : Nat} → WideColumn.Column d → Nat → W512
  | 0, WideColumn.Column.one a, _ => a
  | _+1, WideColumn.Column.pair a b, j => atNumber (if j%2 = 1 then b else a) (j/2)

private theorem atNumber_eq (v : WideColumn.Column d) (i : VectorBits d) :
    (atNumber v (number i)).bits = (WideColumn.write v).get i := by
  induction v with
  | one => rfl
  | pair a b l r =>
    have div (n : Nat) (b : Bool) : (2*n+b.toNat)/2 = n := by
      cases b <;> simp
      omega
    have bit (n : Nat) (b : Bool) : (2*n+b.toNat)%2 = 1 ↔ b := by cases b <;> simp
    simp only [atNumber,number,WideColumn.write,Table.get,div,bit]
    cases i 0 <;> simp only [Bool.false_eq_true,if_false,if_true,l,r] <;> rfl

private structure Stage (m d : Nat) where
  eval : WideColumn.Column d → WideColumn.Column d → Vector W512 m

variable (r : Field 9)

private def direct (p : Plan (Field 9) d) (xs : Fin m → VectorBits d) : Stage m d :=
  let indices := Vector.ofFn fun j => number (xs j)
  ⟨fun a b =>
    let v := WideColumn.inverse r p a b
    Vector.ofFn fun j => atNumber v indices[j.val]⟩

private theorem direct_eq (p : Plan (Field 9) d) (xs : Fin m → VectorBits d)
    (a b : WideColumn.Column d) (j : Fin m) :
    ((direct r p xs).eval a b)[j.val].bits =
      (normalizedInverse r p (WideColumn.write a) (WideColumn.write b)).get (xs j) := by
  simp only [direct,Vector.getElem_ofFn,atNumber_eq,WideColumn.inverse_eq]
  rfl

@[inline] private def merge (x : Field 9 × Bool) (a b : W512) :=
  let t := WideColumn.mix x.1 a b
  if x.2 then t.xor b else t

private def combineAt (w : Vector (Field 9 × Bool) m) (s : Stage m d) :
    WideColumn.Column (d+1) → WideColumn.Column (d+1) → Vector W512 m
  | WideColumn.Column.pair a b, WideColumn.Column.pair u v =>
    let lo := s.eval a u
    let hi := s.eval b v
    Vector.ofFn fun j => merge w[j.val] lo[j.val] hi[j.val]

private def tail (i : VectorBits (d+1)) : VectorBits d :=
  Fin.tail (α := fun _ => Bool) i

private def prepare : {d : Nat} → Plan (Field 9) d → (Fin m → VectorBits d) → Stage m d
  | 0, p, xs => direct r p xs
  | d+1, .step x z y p, xs =>
    if 2^(d+1) ≤ m then direct r (.step x z y p) xs
    else
      let w := Vector.ofFn fun j => (x.get (tail (xs j)),xs j 0)
      ⟨combineAt w (prepare p (tail ∘ xs))⟩

set_option exponentiation.threshold 512 in
private theorem merge_eq (x a b : Tree (Field 9) d) (i : VectorBits (d+1)) (l h : W512)
    (left : l.bits = a.get (tail i)) (right : h.bits = b.get (tail i)) :
    (merge (x.get (tail i),i 0) l h).bits =
      (Table.pair (both combine x a b).1 (both combine x a b).2).get i := by
  have facts := both_get combine x a b (tail i)
  rw [Table.get]
  change _ = Table.get _ (tail i)
  unfold merge
  cases bit : i 0
  · simp only [Bool.false_eq_true,if_false,WideColumn.mix_eq,left,right]
    exact facts.1.symm
  · simp only [if_true,W512.xor_eq,WideColumn.mix_eq,left,right]
    exact facts.2.symm

private theorem prepare_eq (p : Plan (Field 9) d) (xs : Fin m → VectorBits d)
    (a b : WideColumn.Column d) (j : Fin m) :
    ((prepare r p xs).eval a b)[j.val].bits =
      (normalizedInverse r p (WideColumn.write a) (WideColumn.write b)).get (xs j) := by
  induction p with
  | point => exact direct_eq ..
  | @step d x z y p ih =>
    rw [prepare]
    split
    · exact direct_eq ..
    · cases a with
      | pair a b =>
        cases ‹WideColumn.Column (d+1)› with
        | pair u v =>
          simp only [combineAt,WideColumn.write,normalizedInverse,Vector.getElem_ofFn]
          exact merge_eq x (normalizedInverse r p (WideColumn.write a) (WideColumn.write u))
            (normalizedInverse r p (WideColumn.write b) (WideColumn.write v)) (xs j) _ _ (ih (tail ∘ xs) a u) (ih (tail ∘ xs) b v)

open Proof.Additive (Label)
abbrev Groups (d : Nat) := Label → Array (VectorBits d)

structure Kernel {t d : Nat} (p : Mix (Field t) d) (g : Groups d) where
  run : Tree (Field t) d → Tree (Field t) d → Table (Array (Field t)) 4
  correct : ∀ a b l (i : Fin (g l).size),
    ((run a b).get l)[i.val]? =
      some ((normalizedInverse (p.targets.get l).2 (p.targets.get l).1 a b).get ((g l)[i.val]))

private inductive Job (d : Nat) where
  | empty
  | project {m : Nat} (s : Stage m d)

@[inline] private def store (x : W512) : Field 9 := x.bits

private def Job.run (job : Job d) (a b : WideColumn.Column d) : Array (Field 9) :=
  match job with
  | .empty => #[]
  | .project s => ((s.eval a b).map store).toArray

@[noinline] private def task (r : Field 9) (p : Plan (Field 9) d)
    (points : Array (VectorBits d)) : Job d :=
  if points.size = 0 then .empty
  else .project (prepare r p (fun i : Fin points.size => points[i.val]))

private theorem task_eq (p : Plan (Field 9) d) (points : Array (VectorBits d))
    (a b : WideColumn.Column d) (j : Fin points.size) :
    ((task r p points).run a b)[j.val]? =
      some ((normalizedInverse r p (WideColumn.write a) (WideColumn.write b)).get points[j.val]) := by
  have hn := j.isLt
  rw [task,if_neg (show points.size ≠ 0 by omega)]
  rw [Job.run]
  rw [Array.getElem?_eq_getElem (by simp)]
  rw [Vector.getElem_toArray,Vector.getElem_map]
  exact congrArg some (prepare_eq r p (fun i : Fin points.size => points[i.val]) a b j)

private def native (p : Mix (Field 9) d) (g : Groups d) : Kernel p g where
  run :=
    let jobs : Table _ 4 := Table.build fun l =>
      let u := p.targets.get l
      task u.2 u.1 (g l)
    fun a b =>
      let left := WideColumn.read a
      let right := WideColumn.read b
      Table.build fun l => (jobs.get l).run left right
  correct := by
    intro a b l i
    simp only [Table.get_build,task_eq,WideColumn.write_read]

def compile (t : Nat) (p : Mix (Field t) d) (g : Groups d) : Kernel p g :=
  if h : t = 9 then by subst t; exact native p g
  else
    { run := fun a b => Table.build fun l =>
        let u := p.targets.get l
        let v := normalizedInverse u.2 u.1 a b
        (g l).map (fun i => v.get i)
      correct := by
        intro a b l i
        simp only [Table.get_build,Array.getElem?_map,Array.getElem?_eq_getElem i.isLt,Option.map_some] }

end Uxn.ZK.Transparent.Prune
