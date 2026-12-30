import ZKVM.Transparent.Trials

/-! Compare the actual games, with the original prover as intermediate.
The observer after the replaced call includes all remaining requests. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Oracles
open Proof.Seed (read)
open Proof.Uniform (Distance Gap)
open Code (bits)
open private uniform_draws from ZKVM.Transparent.Privacy
open private reference_bound from ZKVM.Transparent.Security

noncomputable section
variable {n v q B : Nat} (A : Cost.PPT) {F : Party}

private theorem same_game (P : Protocol) (ro : Ordinary F)
    (run : ∀ n r H p, read H (F n r p) =
      ((evaluate P H).prove n r.input r.stdin p).map bits) :
    real (evaluate P) A = game (overlay indexed) A F := by
  have eq (H : Oracle) (n B : Nat) (c : Coins) (t : Nat) (x : Bits) :
      read H (play A B (actual P n) c t x) = read H (play A B (F n) c t x) := by
    induction t generalizing x with
    | zero => rfl
    | succ t ih =>
      rw [play,play,read_bind,read_bind]
      cases request B _ with
      | stop => rfl
      | ask r s _ =>
        rw [respond,respond,read_bind,read_bind,run,← issue_read]
        rw [show Option.map bits ((evaluate P H).prove n r.input r.stdin (column B t c).2) =
          issue H P n r (column B t c).2 from rfl]
        cases issue H P n r (column B t c).2
        · rfl
        · exact ih _
  have ok (n B : Nat) (c : Coins) (t : Nat) (x : Bits) :
      (play A B (F n) c t x).ReadOnly := by
    induction t generalizing x with
    | zero => exact .done _
    | succ t ih =>
      rw [play]
      apply Tree.ReadOnly.bind (steps_read ..)
      intro data
      cases request B data with
      | stop => exact .done _
      | ask r s _ =>
        apply Tree.ReadOnly.bind (ro n r _)
        rintro (_|msg)
        · exact .done _
        · exact ih _
  rw [real_game]
  funext n c
  have a : (trial A (actual P) n c.split.2).ReadOnly :=
    (actual_readonly A P n _ _ _ _).bind fun _ => .done _
  have b : (trial A F n c.split.2).ReadOnly := (ok n _ _ _ _).bind fun _ => .done _
  rw [game,game,overlay_read indexed_supported _ a,overlay_read indexed_supported _ b,
    indexed_read,indexed_read,trial,trial,read_bind,read_bind,eq]

theorem plain_game :
    real maskedSystem A = game (overlay indexed) A (timed receipt) := by
  obtain ⟨P,_,eq,_,_⟩ := programs
  rw [linked P eq]
  exact same_game A P ordinary fun n r H p => by rw [← linked P eq]; exact plain ..

theorem short_game : real system A = game (overlay indexed) A (timed compressed) := by
  obtain ⟨P,eq⟩ := implemented
  rw [eq]
  exact same_game A P nonwriting fun n r H p => by rw [← eq]; exact short ..

private theorem one (r : Run) (w : Observer) (t : Proof.RO.History) {m u : Nat}
    (calls : ∀ z, Calls m (w z))
    (len : t.length ≤ m) (budget : length n r + Queries.budget n r.input r.output ≤ q)
    (primary : q ≤ v) (reserve : m+q ≤ u) :
    Distance (3*n) (2^v*(m+(q+m))) u t
      (sample receipt n r v w) (sample compressed n r v w) := by
  let job : Job := fun p => (receipt n r p).bind w
  have paid (p : Coins) : Calls (Queries.budget n r.input r.output + m) (job p) :=
    (receipt_spec n r p).1.bind calls
  have fixed (a b : Coins) (eq : ∀ i < length n r, a i = b i) : job a = job b := by
    unfold job
    rw [receipt_same n r a b eq]
  have h := hide t job paid fixed (by unfold width; omega : 32 ≤ width n r.input.logSteps)
    (capacity n r) (seed_le n r) (show length n r ≤ v by omega) (show _ + length n r ≤ u by omega)
  simp only [Distance,score,job,filled,win,Tree.run_bind] at h
  simp only [Distance,sample,observe,interpret,compressed,address,win,Tree.run_bind]
  exact h.weaken (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

def penalty (B q : Nat) := B*(cost B q B+(q+cost B q B))

theorem expansion (lim : Limit n (bound A n) q) :
    ∃ k, ∀ m ≥ k, Gap (3*n) (2^m*penalty (bound A n) q)
      (Game.wins m (real maskedSystem A n)) (Game.wins m (real system A n)) := by
  let B := bound A n
  let z := cost B q B
  obtain ⟨a,ha⟩ := uniform_draws (aligned receipt_same) n B
  obtain ⟨b,hb⟩ := uniform_draws (aligned small) n B
  obtain ⟨v,le,rl,sl⟩ := uniform lim (max q (max a b))
  have oneTurn : Local (timed receipt) (timed compressed) n B v z (z+q) (z+(q+z)) := by
    intro r s sr w calls _ t len u room
    rw [ha _ (by omega) r s sr w,hb _ (by omega) r s sr w]
    exact one r w t calls len (lim r s sr) (by omega) room
  obtain ⟨j,plain⟩ := counts A _ (finite receipt_same) n
  obtain ⟨i,seed⟩ := counts A _ (finite small) n
  refine ⟨max (max j i) (2*(room B v+z+(z+q))),fun m hm => ?_⟩
  rw [plain_game,short_game,plain _ (by omega),seed _ (by omega)]
  exact reference_bound A rl sl ordinary oneTurn (by unfold B at *; omega)
    (by unfold z B at *; omega)

end
end Uxn.ZK.Transparent.Expanded
