import ZKVM.Transparent.Experiment

namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Oracles.Simulation (Memo)
open Proof.Seed (read)
open Code (bits decode)

noncomputable section

variable (A : Cost.PPT) (H : Oracle) (P : Protocol) (S : Proof.Simulator)
    (n B : Nat) (c : Coins)

def issue (r : Run) (p : Coins) :=
  bits <$> (evaluate P H).prove n r.input r.stdin p

def simulate (r : Run) (p : Coins) : Session Bits :=
  (bits r.output ++ ·) <$> (simulator S).eval H.answer
      (bits (n,r.input,r.output,r.input.steps)) p

theorem issue_read (r : Run) (p : Coins) :
    issue H P n r p = read H (actual P n r p) := by
  rw [actual,read_bind]; rfl

theorem simulate_serve (r : Run) (p : Coins) (m : Memo) :
    simulate H S n r p (table m) = outcome (serve H (simulated S n r p) m) := by
  simp only [simulate,simulated,serve_bind,serve,Functor.map,StateT.map,sim_eval,outcome]
  cases (serve H (ppt S .simulation (bits (n,r.input,r.output,r.input.steps)) p) m).1 <;> rfl

theorem play_read (t : Nat) (x : Bits) :
    distinguish.play A c H.read (issue H P n) B t x =
      read H (play A B (actual P n) c t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [distinguish.play,play,read_bind,adversary_eval]
    simp only [column,Coins.split]
    rw [show (fun k (_ : Option Bool) => H.read k none) = H.read from rfl]
    generalize A.machine.eval H.read B x _ = msg
    rcases msg with _ | (_|⟨b,_|⟨d,ds⟩⟩)
    · rfl
    · simp only [request,bind,Option.bind_some]
      split
      · split
        · simp [*,guard,-List.length_cons,respond,Proof.Seed.read]
        · simp [*,guard,-List.length_cons,respond,issue_read,read_bind]
          cases read H (actual P n _ _) <;> rfl
      · simp_all
    · rfl
    · simp only [request,bind,Option.bind_some]
      split
      · split
        · simp [*,guard,-List.length_cons,respond,Proof.Seed.read]
        · simp [*,guard,-List.length_cons,respond,issue_read,read_bind]
          cases read H (actual P n _ _) <;> rfl
      · simp [*,guard,-List.length_cons,respond,Proof.Seed.read]

theorem play_serve (t : Nat) (x : Bits) (m : Memo) :
    distinguish.play A c H.answer (simulate H S n) B t x (table m) =
      outcome (serve H (play A B (simulated S n) c t x) m) := by
  induction t generalizing x m with
  | zero => rfl
  | succ t ih =>
    rw [distinguish.play,play,serve_bind]
    simp only [column,Coins.split]
    rw [show (fun k (_ : Option Bool) => H.answer k none) = ordinary H from rfl]
    simp only [bind,StateT.bind,player_eval]
    generalize serve H (exec _ _ _ _ _) m = msg
    rcases msg with ⟨_|(_|⟨b,_|⟨d,ds⟩⟩),m'⟩
    · rfl
    · simp only [request,outcome,Option.map_some,Option.bind_some]
      split
      · split
        · simp [*,guard,respond,serve,liftM]
          rfl
        · simp [*,guard,respond,serve_bind,liftM,StateT.bind,monadLift,MonadLift.monadLift,StateT.lift,simulate_serve]
          cases serve H (simulated S n _ _) m' with
          | mk a j => cases a <;> first | rfl | exact ih _ _
      · simp_all
    · rfl
    · simp only [request,outcome,Option.map_some,Option.bind_some]
      split
      · split
        · simp [*,guard,-List.length_cons,respond,serve,liftM]
          rfl
        · simp [*,guard,-List.length_cons,respond,serve_bind,liftM,StateT.bind,monadLift,MonadLift.monadLift,StateT.lift,simulate_serve]
          cases serve H (simulated S n _ _) m' with
          | mk a j => cases a <;> first | rfl | exact ih _ _
      · simp [*,guard,-List.length_cons,respond,serve,liftM]
        rfl

theorem real_game : real (evaluate P) A = game (overlay indexed) A (actual P) := by
  funext n r
  have idx : Game.withOracle.keyIndex = keyIndex := funext keyIndex_eq
  have ro : (trial A (actual P) n r.split.2).ReadOnly :=
    (actual_readonly A P n _ _ _ _).bind fun _ => .done _
  rw [real,Game.withOracle,idx,game,overlay_read indexed_supported _ ro,indexed_read,
    trial,read_bind,Proof.Seed.read]
  exact congrArg (· == some true) (play_read A _ P n (bound A n) r.split.2 _ _)

theorem ideal_game : ideal (simulator S) A = game (overlay indexed) A (simulated S) := by
  funext n r
  have idx : Game.withOracle.keyIndex = keyIndex := funext keyIndex_eq
  rw [ideal,Game.withOracle,idx,game]
  let H : Oracle := r.split.1 ∘ keyIndex
  change ((distinguish.play A r.split.2 H.answer (simulate H S n)
    (bound A n) (bound A n) (bits n)).run' (table []) == some true) =
      ((trial A (simulated S) n r.split.2).run (overlay indexed) (r.split.1,[])).1
  rw [serve_indexed,trial,serve_bind,serve]
  simp only [StateT.run',play_serve,outcome,H]
  generalize serve _ _ _ = v
  rcases v with ⟨_|a,m⟩ <;> rfl

end
end Uxn.ZK.Transparent
