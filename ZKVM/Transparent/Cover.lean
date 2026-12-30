import ZKVM.Transparent.Visits

/-! The guessing loss counts all earlier keys, the ordinary prover,
and the entire adaptive continuation. Earlier expansions themselves
are included in the prior history, so collisions require no separate
independence assumption. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Oracles
open Proof.Uniform (Distance Rare Gap tally tape Tapes oracle)
open Proof.RO (History)

noncomputable section
variable {n d l q z u v : Nat} (t : History)

abbrev Job := Coins → Client (Option Bool)
def filled (n d l : Nat) (job : Job) : Job := fun p =>
  (fetch (key d (tag n (secret n p))) l).bind job

def score (v : Nat) (job : Job) (g : Proof.Oracle) := tally v (fun r => win (job r) g)

def result (job : Job) (x : Tapes u v) :=
  ((job (tape x.2)).run reference (oracle t x)).1 == some true

variable (job : Job) (limit : ∀ p, Calls q (job p))
  (depends : ∀ a b : Coins, (∀ i < l, a i = b i) → job a = job b)
  (big : 32 ≤ d) (fits : l ≤ 2^d) (space : 3*n ≤ l) (room : l ≤ v)

include limit depends big fits space room in
theorem compare (enough : q ≤ z) (x : Tapes (z+l) v)
    (clear : List.ofFn ((hidden z space).get x) ∉
      candidates n (job (tape x.2)) (oracle t x)) :
    result t job x = result t (filled n d l job) (swap z room x) := by
  let y := swap z room x
  let s := secret n (tape y.2)
  let f := key d (tag n s)
  let a := (fetch f l).run reference (oracle t y)
  have good : s ∉ candidates n (job (tape x.2)) (oracle t x) := by
    rw [show s = _ from seed_at room x space]
    exact clear
  have tag_eq (i : Nat) : guess n (f i) = s := extract List.length_ofFn big _
  have new (i : Nat) (_ : i < l) : (oracle t y).table.lookup (f i) = none :=
    absent good _ (tag_eq i)
  obtain ⟨coins,left,right⟩ := fresh f l (oracle t y) new fun _ i _ j =>
    keys (i.trans_le fits) (j.trans_le fits)
  have same : job a.1 = job (tape x.2) :=
    depends _ _ fun i hi => (coins i hi).trans (first room x hi)
  have eq : ((job (tape x.2)).run reference (oracle t x)).1 =
      ((job (tape x.2)).run reference a.2).1 := by
    apply untouched good (limit _)
    · intro i hi
      exact ((left i).trans (rest room x (hi.trans_le enough))).symm
    · intro k miss
      exact (right k (fun i _ h => miss (h.symm ▸ tag_eq i))).symm
  unfold result filled
  rw [Tree.run_bind]
  change _ = (((job a.1).run reference a.2).1 == some true)
  rw [same,eq]

include limit depends big fits space in
theorem cover (fit : l ≤ v) (enough : q ≤ z) :
    Distance (3*n) (2^v*(t.length+q)) (z+l) t (score v job) (score v (filled n d l job)) := by
  let attempts := fun x : Tapes (z+l) v => candidates n (job (tape x.2)) (oracle t x)
  have rare : Rare (3*n) (t.length+q) fun x => List.ofFn ((hidden z space).get x) ∈ attempts x := by
    refine Rare.guess (hidden z space) attempts (fun _ => candidate_bound n (limit _) _) ?_
    intro x b
    exact stable n (limit (tape x.2)) (fun _ h => hidden_before x space b (h.trans_le enough)) rfl
  have h := Gap.permute (result t job) (result t (filled n d l job)) (swap z fit)
    (rare.cover (fun x ne => by
      by_contra miss
      exact ne (compare t job limit depends big fits space fit enough x miss)))
  rw [Fintype.card_prod,Proof.Proximity.Cube.card_bits,Proof.Proximity.Cube.card_bits,
    Nat.mul_assoc,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h

include limit depends big fits space in
theorem hide (fit : l ≤ v) (enough : q+l ≤ u) :
    Distance (3*n) (2^v*(t.length+q)) u t (score v job) (score v (filled n d l job)) := by
  obtain ⟨z,rfl⟩ : ∃ z, u = z+l := ⟨u-l,by omega⟩
  exact cover t job limit depends big fits space fit (by omega)

end
end Uxn.ZK.Transparent.Expanded
