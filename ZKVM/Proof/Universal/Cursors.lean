import ZKVM.Proof.Universal.Path
import ZKVM.Proof.Universal.ArgumentOrder

/-! A private execution reads an increasing subsequence of the public
argument cells. Both a completed argument and one skipped by the VM
advance the outer cursor. No skipped suffix is included in the witness. -/
namespace Uxn.ZK.Proof.Universal.Console
open Arguments

def query (args : List String) : Mode → Option Packet
  | .poll (.arg i j) => some ⟨i,j,lookup args i j⟩
  | _ => none

def older (p : Packet) (i j : Nat) :=
  p.index < i ∨ p.index = i ∧ p.offset < j

def Ready (args : List String) (t : Nat) (past : List Packet) : Resume → Prop
  | .arg i j => i < args.length ∧ j ≤ (current args i).length ∧
      i ≤ t ∧ j ≤ t ∧ ∀ p ∈ past, older p i j
  | _ => True

def Aligned (args : List String) (t : Nat) (past : List Packet) : Mode → Prop
  | .reset => past = []
  | .eval r | .deliver _ _ r | .poll r => Ready args t past r

variable {args : List String} {s : State} {t : Nat} {past : List Packet}
  {r : Regs} {a : List Access} {next : State} {ws : List Host.Write}

theorem Ready.later {m : Resume} (ok : Ready args t past m) : Ready args (t+1) past m := by
  cases m <;> simp only [Ready] at *
  · exact ⟨ok.1,ok.2.1,by omega,by omega,ok.2.2.2.2⟩

theorem Ready.first_arg (args : List String) (t : Nat) :
    Ready args t [] (first args.isEmpty 0) := by
  unfold first
  split
  · trivial
  · simp_all [Ready,List.length_pos_iff]

theorem Aligned.argument {i j : Nat} (ok : Ready args t past (.arg i j)) (status : Byte) :
    Aligned args (t+1) (⟨i,j,lookup args i j⟩ :: past)
      (Console.argument i j (lookup args i j) status) := by
  obtain ⟨ind,pos,it,jt,prev⟩ := ok
  unfold Console.argument
  split
  · rename_i go
    have live : (current args i)[j]?.getD 0 ≠ 0 := by
      simpa [lookup] using (Bool.and_eq_true _ _).mp go |>.2
    have lt : j < (current args i).length := by
      by_contra! ge
      simp [List.getElem?_eq_none ge] at live
    refine ⟨ind,lt,by omega,by omega,?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact Or.inr ⟨rfl,Nat.lt_succ_self _⟩
    have := prev p old
    unfold older at *
    omega
  · unfold first
    split
    · trivial
    rename_i more
    have lt : i+1 < args.length := by
      simp [lookup] at more
      omega
    refine ⟨lt,Nat.zero_le _,by omega,Nat.zero_le _,?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact Or.inl (Nat.lt_succ_self _)
    have := prev p old
    unfold older at *
    omega

theorem Aligned.move (ok : Aligned args t past s.mode)
    (m : Bus.Matches (action args s) a (.move next ws)) :
    Aligned args (t+1) ((query args s.mode).toList ++ past) next.mode := by
  rcases s with ⟨r,_|k|⟨b,d,k⟩|k⟩
  · obtain ⟨u,_,eq⟩ := (Bus.matches_map _ (reset args.isEmpty) _ _).mp m
    change past = [] at ok
    subst past
    unfold reset at eq
    split at eq <;> cases eq
    · simp only [query,Option.toList_none,List.nil_append,Aligned]
      split
      · trivial
      · exact Ready.first_arg ..
    · rfl
  · obtain ⟨u,_,eq⟩ := (Bus.matches_map _ (fun v => finish v k) _ _).mp m
    cases eq
    simp only [query,Option.toList_none,List.nil_append]
    split <;> exact Ready.later ok
  · cases m with | write m =>
      cases m with | write m =>
        simp only [deliver] at m
        split at m <;> cases m <;> exact Ready.later ok
  · cases m with
    | read m =>
      cases k with
      | arg i j =>
        cases m
        exact Aligned.argument ok _
      | stdin =>
        simp only [poll] at m
        split at m <;> cases m
        trivial
      | done => cases m

theorem Aligned.query_ok {x : PublicInput} {p : Packet} {m : Mode}
    (ok : Aligned x.args t past m) (time : t < x.steps) (hit : query x.args m = some p) :
    p ∈ table x ∧ ∀ q ∈ past, Before q p := by
  cases m <;> simp only [query] at hit
  case poll k =>
    cases k <;> cases hit
    obtain ⟨i,j,it,jt,prev⟩ := ok
    exact ⟨mem_iff.mpr ⟨lt_min (lt_of_le_of_lt it time) i,
      lt_min (lt_of_le_of_lt jt time) (Nat.lt_succ_of_le j),rfl⟩,prev⟩
  all_goals contradiction

end Uxn.ZK.Proof.Universal.Console
