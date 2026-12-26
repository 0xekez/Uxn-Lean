import ZKVM.Proof.Universal.ControllerHistory

namespace Uxn.ZK.Proof.Universal.Controller.Capture
open Console

def remaining (args : List String) (w : Stdin) (bs : List Item) : Resume → Prop
  | .arg i j => bs = block (args.drop (i+1)).isEmpty ((Console.current args i).drop j) ++
      tape (args.drop (i+1)) w
  | .stdin => bs = stdin w
  | .done => True

def awaits (args : List String) (w : Stdin) (bs : List Item) : Console.Mode → Prop
  | .reset => bs = tape args w
  | .eval k | .deliver _ _ k | .poll k => remaining args w bs k

def Ready (args : List String) (w : Stdin) (bs : List Item) (s : Console.State) :=
  bs ≠ [] ∧ awaits args w bs s.mode

theorem tape_ne (args : List String) (w : Stdin) : tape args w ≠ [] := by
  simp [tape,stdin]

theorem first_ready (args : List String) (w : Stdin) (i : Nat) :
    remaining args w (tape (args.drop i) w) (Console.first (args.drop i).isEmpty i) := by
  have head : args[i]? = (args.drop i).head? := by simp
  cases eq : args.drop i with
  | nil => rfl
  | cons a ss =>
    have tail := congrArg List.tail eq
    simp only [List.tail_drop,List.tail_cons] at tail
    simp [Console.first,remaining,Console.current,head,eq,tail,tape,arguments,List.append_assoc]

theorem reset_ready (args : List String) (w : Stdin) (bs : List Item) (r : Regs) (a : Retire)
    {u : Console.State} {ws : List Host.Write}
    (eq : Console.reset args.isEmpty a = .move u ws)
    (ok : Ready args w bs ⟨r,.reset⟩) : Ready args w bs u := by
  have h : bs = tape args w := ok.2
  subst bs
  unfold Console.reset at eq
  split at eq
  · cases eq
    refine ⟨ok.1,?_⟩
    split
    · trivial
    · simpa only [List.drop_zero,awaits] using first_ready args w 0
  · cases eq
    exact ⟨ok.1,rfl⟩

theorem finish_ready (args : List String) (w : Stdin) (bs : List Item) (r : Regs)
    (a : Retire) (k : Resume) {u : Console.State} {ws : List Host.Write}
    (eq : Console.finish a k = .move u ws)
    (ok : Ready args w bs ⟨r,.eval k⟩) : Ready args w bs u := by
  unfold Console.finish at eq
  cases eq
  split <;> exact ok

theorem deliver_ready (args : List String) (w : Stdin) (bs : List Item) (r : Regs)
    (k : Resume) (v t : Byte) {u : Console.State} {ws : List Host.Write}
    (eq : Console.deliver r k = .move u ws)
    (ok : Ready args w bs ⟨r,.deliver v t k⟩) : Ready args w bs u := by
  unfold Console.deliver at eq
  split at eq <;> cases eq <;> exact ok

theorem head_token (w : Stdin) :
    stdin w = (false,w.head?) :: (stdin w).tail := by cases w <;> rfl

theorem tail_ne (w : Stdin) : (stdin w).tail ≠ [] := by
  cases w <;> simp [stdin]

theorem read_ready (args : List String) (r : Regs) (w : Stdin) :
    Ready args w.tail (stdin w).tail (Console.read r w.head?) := by
  cases w <;> exact ⟨tail_ne _,by first | rfl | trivial⟩

def observed (x : PublicInput) (s : Console.State) (m : Store) (eof : Bool)
    (bs : List Item) (ys : List Tick) :=
  Runs step (pack m s x.args.isEmpty eof false) bs
    (ys.map (fun t => Compact.pageWord x (some t)))

variable {x : PublicInput} {s u : Console.State} {m t : Store} {eof : Bool}
    {bs : List Item} {ys : List Tick} {ws : List Host.Write} {r : Console.Result}

theorem internal (nt : take s.mode = false) (ne : bs ≠ [])
    (eq : (action x.args s).run m = (.move u ws,t))
    (next : observed x u t eof bs ys) :
    observed x s m eof bs (event x.args m s eof none (.move u ws) :: ys) := by
  obtain ⟨a,bs,rfl⟩ := List.exists_cons_of_ne_nil ne
  have vis : Visible x.args a s.mode := by
    cases h : s.mode <;> rw [h] at nt <;> trivial
  have sk : skipping m a s.mode = false := by
    cases h : s.mode <;> rw [h] at nt <;> first | rfl | contradiction
  have h := execute x s m eof a vis
  dsimp only at h
  rw [eq,nt,sk] at h
  have go := Runs.again (q := pack m s x.args.isEmpty eof false) (step := step) (a := a)
    (xs := bs) (out := ys.map (fun t => Compact.pageWord x (some t))) (by rw [h])
    (by rw [h]; exact next)
  rw [h] at go
  exact go

theorem external (a : Item) (nt : take s.mode = true) (vis : Visible x.args a s.mode)
    (eq : (action x.args s).run m = (r,t))
    (next : Runs step (complete x.args.isEmpty eof (skipping m a s.mode) t a r) bs
      (ys.map (fun v => Compact.pageWord x (some v)))) :
    observed x s m eof (a::bs) (event x.args m s eof (token a r) r :: ys) := by
  have h := execute x s m eof a vis
  dsimp only at h
  rw [eq,nt] at h
  have go := Runs.take (q := pack m s x.args.isEmpty eof false) (step := step) (a := a)
    (xs := bs) (out := ys.map (fun v => Compact.pageWord x (some v))) (by rw [h])
    (by rw [h]; exact next)
  rw [h] at go
  exact go

end Uxn.ZK.Proof.Universal.Controller.Capture
