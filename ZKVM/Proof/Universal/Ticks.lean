import ZKVM.Proof.Universal.Cursors
import ZKVM.Proof.Universal.Cpu.Transition

/-! An executable local witness from a trace. The one-time read of
each transaction supplies the next register file and continuation.
A controller row has at most one write and one public argument lookup. -/
namespace Uxn.ZK.Proof.Universal.Console
open Arguments

structure Tick where
  prior : State
  eof : Bool
  sample : Sample
  result : Result

def Tick.request (u : Tick) (args : List String) := query args u.prior.mode

def Result.writes : Result → List Host.Write
  | .move _ ws => ws
  | _ => []

def Tick.event (u : Tick) := u.result.writes.head?

def ticks (args : List String) (s : State) (eof : Bool) : List Sample → List Tick
  | [] => []
  | r::rs =>
    let e := (action args s).supply r.accesses
    ⟨s,eof,r,e⟩ :: match e with
    | .stop _ => []
    | .move next _ => ticks args next eof rs
    | .input reg => ticks args (read reg r.token) r.token.isNone rs

variable {args : List String} {n : Nat} {s : State} {eof : Bool}
  {xs : List Sample} {y : PublicOutput}

theorem bounds {e : Result} {a : List Access} (m : Bus.Matches (action args s) a e) :
    a.length ≤ 13 ∧ e.writes.length ≤ 1 := by
  rcases s with ⟨r,_|k|⟨b,d,k⟩|k⟩
  · obtain ⟨u,hit,rfl⟩ := (Bus.matches_map _ (reset args.isEmpty) _ _).mp m
    have h := Cpu.Body.matches_bounds _ _ _ hit
    unfold reset
    split <;> exact h
  · obtain ⟨u,hit,rfl⟩ := (Bus.matches_map _ (fun v => finish v k) _ _).mp m
    exact Cpu.Body.matches_bounds _ _ _ hit
  · cases m with | write m =>
      cases m with | write m =>
        cases m
        exact ⟨by simp,by simp [deliver,Result.writes]⟩
  · cases m with | read m =>
      cases m
      cases k with
      | arg | done => exact ⟨by simp,Nat.zero_le _⟩
      | stdin =>
        simp only [poll]
        split <;> exact ⟨by simp,Nat.zero_le _⟩

theorem Path.samples (p : Path args n s eof xs y) :
    (ticks args s eof xs).map Tick.sample = xs := by
  induction p with
  | stop m => simp [ticks,m.supply_eq]
  | move m _ ih => simp [ticks,m.supply_eq,ih]
  | input m _ _ ih => simp [ticks,m.supply_eq,ih]

theorem Path.length (p : Path args n s eof xs y) : (ticks args s eof xs).length = xs.length := by
  simpa using congrArg List.length p.samples

theorem Path.accesses (p : Path args n s eof xs y) :
    ∀ r ∈ xs, r.accesses.length ≤ 13 := by
  induction p with
  | stop m => simpa using (bounds m).1
  | move m _ ih | input m _ _ ih => simp [(bounds m).1]; exact ih

theorem Path.writes (p : Path args n s eof xs y) :
    (ticks args s eof xs).filterMap Tick.event = y.writes := by
  induction p with
  | stop m => simp [ticks,m.supply_eq,Tick.event,Result.writes]
  | @move _ _ _ ws _ _ _ _ _ m _ ih =>
    have small : ws.length ≤ 1 := (bounds m).2
    rw [ticks,m.supply_eq]
    cases ws with
    | nil => exact ih
    | cons w rest =>
      have : rest = [] := by simpa using small
      subst rest
      exact congrArg (w :: ·) ih
  | input m _ _ ih =>
    rw [ticks,m.supply_eq]
    exact ih

def queries (args : List String) (us : List Tick) :=
  us.filterMap (fun u => u.request args)

def Ordered (x : PublicInput) (past ps : List Packet) :=
  ps.Pairwise Before ∧ ∀ p ∈ ps, p ∈ table x ∧ ∀ q ∈ past, Before q p

theorem Ordered.cons {x : PublicInput} {past ps : List Packet} {t : Nat} {u : Tick}
    (ok : Aligned x.args t past u.prior.mode) (time : t < x.steps)
    (rest : Ordered x ((u.request x.args).toList ++ past) ps) :
    Ordered x past ((u.request x.args).toList ++ ps) := by
  cases eq : u.request x.args with
  | none => rw [eq] at rest; exact rest
  | some p =>
    rw [eq] at rest
    have first := ok.query_ok time eq
    exact ⟨List.pairwise_cons.mpr ⟨fun q mem => (rest.2 q mem).2 _ List.mem_cons_self,rest.1⟩,by
      intro q mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact first
      · exact ⟨(rest.2 q mem).1, fun z hz => (rest.2 q mem).2 z (List.mem_cons_of_mem _ hz)⟩⟩

theorem queries_cons (args : List String) (u : Tick) (us : List Tick) :
    queries args (u::us) = (u.request args).toList ++ queries args us := by
  simp only [queries,List.filterMap_cons]
  cases u.request args <;> rfl

theorem Path.ordered {x : PublicInput} (p : Path x.args n s eof xs y)
    {past : List Packet} {t : Nat} (aligned : Aligned x.args t past s.mode)
    (time : t+n ≤ x.steps) :
    Ordered x past (queries x.args (ticks x.args s eof xs)) := by
  induction p generalizing t past with
  | stop m =>
    rw [ticks,m.supply_eq,queries_cons]
    apply Ordered.cons aligned (by omega)
    exact ⟨List.Pairwise.nil,by simp [queries]⟩
  | move m _ ih =>
    rw [ticks,m.supply_eq,queries_cons]
    apply Ordered.cons aligned (by omega)
    exact ih (aligned.move m) (by omega)
  | @input _ _ r _ token _ _ _ m _ _ ih =>
    rw [ticks,m.supply_eq,queries_cons]
    apply Ordered.cons aligned (by omega)
    exact ih (t := t+1) (by cases token <;> trivial) (by omega)

theorem requests {x : PublicInput} (p : Path x.args x.steps (initial x) false xs y) :
    (queries x.args (ticks x.args (initial x) false xs)).Sublist (table x) := by
  have ok := p.ordered (x := x) (t := 0) (past := []) rfl (by omega)
  exact sublist ok.1 (fun q mem => (ok.2 q mem).1)

end Uxn.ZK.Proof.Universal.Console
