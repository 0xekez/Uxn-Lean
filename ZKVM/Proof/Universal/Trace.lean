import ZKVM.Proof.Universal.Host
import ZKVM.Proof.Universal.Architecture
import ZKVM.Proof.Universal.Memory

/-! A row contains one local transaction and, only for an input request,
the optional byte returned by the host. The time-ordered and address-ordered
tables can be related without carrying a memory image between rows. -/
namespace Uxn.ZK.Proof.Universal

structure Sample where
  accesses : List Access
  token : Option UInt8

structure Trace where
  rows : List Sample
  memory : List Entry

def traffic (xs : List Sample) := xs.flatMap Sample.accesses

def record (cpu : Cpu) : Nat → Control → Store → Stdin → List Sample
  | 0, _, _, _ => []
  | n+1, q, m, w =>
    let p := host cpu q
    let a := p.record m
    let t := p.run m
    match t.1 with
    | .stop _ => [⟨a,none⟩]
    | .move next _ => ⟨a,none⟩ :: record cpu n next t.2 w
    | .input r => ⟨a,w.head?⟩ :: record cpu n (afterRead r w.head?) t.2 w.tail

def trace (cpu : Cpu) (x : PublicInput) (w : Stdin) : Trace :=
  let rows := record cpu x.steps (start x) (initial x) w
  ⟨rows,sort (traffic rows)⟩

/-- The only cross-row input constraint is sticky EOF. In particular, the
unused suffix of a private stream never enters the witness. -/
inductive Links (cpu : Cpu) : Nat → Control → Bool → List Sample → PublicOutput → Prop
  | stop : Bus.Matches (host cpu q) a (.stop c) →
      Links cpu (n+1) q eof [⟨a,none⟩] ⟨[],c⟩
  | move : Bus.Matches (host cpu q) a (.move next ws) →
      Links cpu n next eof xs ⟨rest,c⟩ →
      Links cpu (n+1) q eof (⟨a,none⟩ :: xs) ⟨ws ++ rest,c⟩
  | input : Bus.Matches (host cpu q) a (.input r) →
      (eof = true → t = none) →
      Links cpu n (afterRead r t) t.isNone xs y →
      Links cpu (n+1) q eof (⟨a,t⟩ :: xs) y

variable {cpu : Cpu}

theorem Links.bounded {n q eof xs y} (h : Links cpu n q eof xs y) :
    xs.length ≤ n := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem record_honest (ok : CpuLaw cpu) (n : Nat) (q : Control) (m : Store)
    (w : Stdin) (y : PublicOutput) (eof : Bool) (end_ : eof = true → w = [])
    (h : Finishes n (state q m) w y) :
    Links cpu n q eof (record cpu n q m w) y ∧ Consistent m (traffic (record cpu n q m w)) := by
  induction n generalizing q m w y eof with
  | zero => cases (show False from h)
  | succ n ih =>
    rw [reduction ok] at h
    have localRow := (host cpu q).recorded m
    rw [record]
    cases he : ((host cpu q).run m).1 with
    | stop c =>
      simp only [he,Continues] at h localRow
      obtain ⟨ws,k⟩ := y
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.stop localRow, (Bus.sequence _ _ []).mpr trivial⟩
    | move next out =>
      simp only [he,Continues] at h localRow
      obtain ⟨ws,k⟩ := y
      obtain ⟨rest,rfl,tail⟩ := h
      obtain ⟨links,mem⟩ := ih _ _ _ _ _ end_ tail
      exact ⟨.move localRow links,(Bus.sequence _ _ _).mpr mem⟩
    | input r =>
      simp only [he,Continues] at h localRow
      have last : w.head?.isNone = true → w.tail = [] := by cases w <;> simp
      obtain ⟨links,mem⟩ := ih _ _ _ _ _ last h
      exact ⟨.input localRow (by intro e; rw [end_ e]; rfl) links,(Bus.sequence _ _ _).mpr mem⟩

/-- The successful input reads, in order, are themselves a witness.
After the first EOF, the remaining trace supplies no bytes. -/
theorem Links.extract (ok : CpuLaw cpu) {n q eof xs y} (h : Links cpu n q eof xs y)
    (m : Store) (mem : Consistent m (traffic xs)) :
    let w := xs.filterMap Sample.token
    (eof = true → w = []) ∧ Finishes n (state q m) w y := by
  induction h generalizing m with
  | stop match_ =>
    obtain ⟨eq,_⟩ := match_.sound (ys := []) mem
    refine ⟨fun _ => rfl,?_⟩
    rw [reduction ok]
    simp only [eq,Continues,and_self]
  | move match_ _ ih =>
    simp only [traffic,List.flatMap_cons] at mem
    obtain ⟨eq,rest⟩ := match_.sound mem
    obtain ⟨last,tail⟩ := ih _ rest
    refine ⟨last,?_⟩
    rw [reduction ok]
    simp only [eq,Continues]
    exact ⟨_,rfl,tail⟩
  | @input q a r eof t n xs y match_ last _ ih =>
    simp only [traffic,List.flatMap_cons] at mem
    obtain ⟨eq,rest⟩ := match_.sound mem
    obtain ⟨end_,tail⟩ := ih _ rest
    cases t with
    | none =>
      have empty := end_ rfl
      refine ⟨fun _ => empty,?_⟩
      rw [reduction ok]
      simp only [eq,Continues,List.filterMap_cons,empty]
      rw [empty] at tail
      exact tail
    | some b =>
      refine ⟨(fun e => nomatch last e),?_⟩
      rw [reduction ok]
      simp only [eq,Continues]
      exact tail

/-- Consistent memory and linked steps suffice to reconstruct a run from
the public initial state. The memory check may be discharged separately. -/
theorem Links.executes (ok : CpuLaw cpu) {x : PublicInput} {y : PublicOutput} {xs : List Sample}
    (steps : Links cpu x.steps (start x) false xs y) (rom : x.rom.size ≤ 0xff00)
    (mem : Consistent (initial x) (traffic xs)) : Executes x (xs.filterMap Sample.token) y := by
  have finished := (steps.extract ok _ mem).2
  rw [state_start] at finished
  exact ⟨rom,finished⟩

def Valid (cpu : Cpu) (x : PublicInput) (y : PublicOutput) (t : Trace) : Prop :=
  x.rom.size ≤ 0xff00 ∧ Links cpu x.steps (start x) false t.rows y ∧
  Chain (initial x) none t.memory ∧ t.memory.Perm (traffic t.rows).zipIdx

/-- A valid trace runs on precisely the bytes it consumed. -/
theorem Valid.executes (ok : CpuLaw cpu) {x : PublicInput} {y : PublicOutput} {t : Trace}
    (valid : Valid cpu x y t) : Executes x (t.rows.filterMap Sample.token) y := by
  obtain ⟨size,links,chain,perm⟩ := valid
  exact links.executes ok size (sort_correct.2.2 _ _ _ perm chain)

def front (ok : CpuLaw cpu) : Front Trace where
  trace := trace cpu
  valid := Valid cpu
  honest run := by
    obtain ⟨size,execution⟩ := run.finished
    rw [show run.input.toInvocation.rom = run.input.rom from rfl,
      show run.input.toInvocation.args = run.input.args from rfl,← state_start] at execution
    obtain ⟨h,mem⟩ := record_honest ok _ _ _ _ _ false (by simp) execution
    exact ⟨size,h,sort_correct.2.1 _ _ mem,sort_perm _⟩
  extract _ _ t valid := ⟨t.rows.filterMap Sample.token,valid.executes ok⟩

end Uxn.ZK.Proof.Universal
