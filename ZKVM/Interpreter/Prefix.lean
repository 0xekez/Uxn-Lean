import ZKVM.Interpreter.Events
import Mathlib.Data.Set.Card
import Std.Data.HashSet.Lemmas

/-!
The public phase runs reset and the argument callbacks. Each finite-state
transition of the reader emits the number of host ticks and the ordered
writes of that event. The resulting stream uses a separate tag for writes
so that both tags can also occur as ordinary output bytes.
-/

namespace Uxn.ZK.Interpreter

open Uxn.ZK.Interpreter.Stream Host

def markTick : Host.Write := .stdout 0
def markWrite : Host.Write := .stdout 1

def pack (time : Nat) (ws : Writes) : Writes :=
  List.replicate time markTick ++ ws.flatMap (fun w => [markWrite, w])

inductive Annotates : Writes → Nat → Writes → Prop
  | nil : Annotates [] 0 []
  | tick (tail : Annotates xs t ws) : Annotates (markTick :: xs) (t+1) ws
  | emit (tail : Annotates xs t ws) : Annotates (markWrite :: w :: xs) t (w :: ws)

namespace Annotates

theorem append (first : Annotates xs t ws) (second : Annotates ys u vs) :
    Annotates (xs ++ ys) (t+u) (ws ++ vs) := by
  induction first with
  | nil => simpa
  | tick _ ih => rw [Nat.succ_add]; exact .tick ih
  | emit _ ih => exact .emit ih

theorem unique (a : Annotates xs t ws) (b : Annotates xs u vs) : t = u ∧ ws = vs := by
  induction a generalizing u vs with
  | nil => cases b; exact ⟨rfl, rfl⟩
  | tick _ ih =>
    cases b with
    | tick tail => exact ⟨congrArg Nat.succ (ih tail).1, (ih tail).2⟩
  | emit _ ih =>
    cases b with
    | emit tail => exact ⟨(ih tail).1, congrArg _ (ih tail).2⟩

theorem pack (t : Nat) (ws : Writes) : Annotates (Interpreter.pack t ws) t ws := by
  induction t with
  | zero =>
    simp only [Interpreter.pack, List.replicate_zero, List.nil_append]
    induction ws with
    | nil => exact .nil
    | cons _ _ ih => exact .emit ih
  | succ _ ih =>
    rw [Interpreter.pack, List.replicate_succ]
    exact .tick ih

theorem append_iff (h : Annotates xs t ws) :
    Annotates (xs ++ ys) u vs ↔ ∃ v bs, Annotates ys v bs ∧ u = t + v ∧ vs = ws ++ bs := by
  constructor
  · intro a
    induction h generalizing u vs with
    | nil => exact ⟨_, _, a, (Nat.zero_add _).symm, rfl⟩
    | tick _ ih =>
      cases a with
      | tick tail =>
        obtain ⟨v,bs,ha,rfl,rfl⟩ := ih tail
        exact ⟨_, _, ha, (Nat.succ_add ..).symm, rfl⟩
    | emit _ ih =>
      cases a with
      | emit tail =>
        obtain ⟨v,bs,ha,rfl,rfl⟩ := ih tail
        exact ⟨_, _, ha, rfl, rfl⟩
  · rintro ⟨_, _, a, rfl, rfl⟩
    exact h.append a

end Annotates

namespace Prefix

private theorem unseen_lt {seen : Std.HashSet Frame} {x : Frame} (h : x ∉ seen) :
    Set.ncard {y | y ∉ seen.insert x} < Set.ncard {y | y ∉ seen} := by
  refine Set.ncard_lt_ncard ?_
  refine ⟨fun y hy h' => hy (Std.HashSet.mem_insert.mpr (.inr h')), ?_⟩
  exact fun hh => hh h Std.HashSet.mem_insert_self

/-- Count instructions in a callback, sampling a frame every 256 ticks
after a warm-up. A repeated frame certifies divergence. -/
private def walk (delay : Nat) (seen : Std.HashSet Frame) (f : Frame)
    (time : Nat) (acc : Writes) : Option (Frame × Nat × Writes) :=
  let t := f.tick
  let writes := t.writes.reverse ++ acc
  if t.brk then some (t.frame, time+1, writes.reverse)
  else
    match delay with
    | n+1 => walk n seen t.frame (time+1) writes
    | 0 =>
      if f ∈ seen then none else walk 255 (seen.insert f) t.frame (time+1) writes
termination_by (Set.ncard {x | x ∉ seen}, delay)
decreasing_by
  · exact .right _ (Nat.lt_succ_self _)
  · exact .left _ _ (unseen_lt (by assumption))

private theorem length_eq (h : Block f n g ws) (e : Block f m g' ws') : n = m := by
  induction h generalizing m ws' with
  | last b => cases e <;> simp_all
  | more b _ ih =>
    cases e with
    | last => simp_all
    | more _ t => exact congrArg Nat.succ (ih t)

private theorem walk_sound (delay : Nat) (seen : Std.HashSet Frame) (f : Frame)
    (time : Nat) (acc : Writes) (h : walk delay seen f time acc = some (g,n,ws)) :
    ∃ t bs, Block f t g bs ∧ n = time+t ∧ ws = acc.reverse ++ bs := by
  fun_induction walk delay seen f time acc with
  | case1 delay seen f time acc t writes ht =>
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h) |>.imp_right Prod.mk.inj
    exact ⟨1, _, .last ht, rfl, by simp [writes,t]⟩
  | case3 => contradiction
  | case2 seen f time acc t writes ht n ih | case4 seen f time acc t writes ht _ ih =>
    obtain ⟨i, bs, b, e, r⟩ := ih h
    exact ⟨i + 1, _, .more (Bool.eq_false_iff.mpr ht) b, by omega, by simpa [t,writes] using r⟩

private theorem walk_complete (h : Block f n g ws) (delay : Nat) (seen : Std.HashSet Frame)
    (time : Nat) (acc : Writes) (earlier : ∀ x ∈ seen, ∀ m ys, Block x m g ys → n < m) :
    walk delay seen f time acc = some (g, time+n, acc.reverse ++ ws) := by
  induction h generalizing delay seen time acc with
  | last b => rw [walk.eq_def]; simp [b]
  | @more n g ws f b tail ih =>
    rw [walk.eq_def]
    simp only [b, Bool.false_eq_true, ↓reduceIte]
    cases delay with
    | succ delay =>
      dsimp only
      rw [ih delay seen _ _ (fun x hx m ys h => Nat.lt_of_succ_lt (earlier x hx m ys h))]
      simp [Nat.add_right_comm time 1 n, Nat.add_assoc]
    | zero =>
      have fresh : f ∉ seen := fun hf => (Nat.lt_irrefl _) (earlier f hf _ _ (.more b tail))
      have prior : ∀ x ∈ seen.insert f, ∀ m ys, Block x m g ys → n < m := by
        intro x hx m ys h
        rcases Std.HashSet.mem_insert.mp hx with hx | hx
        · obtain rfl := beq_iff_eq.mp hx
          rw [length_eq h (.more b tail)]
          exact Nat.lt_succ_self _
        · exact Nat.lt_of_succ_lt (earlier x hx m ys h)
      simp only [fresh, ↓reduceIte]
      rw [ih 255 _ _ _ prior]
      simp [Nat.add_right_comm time 1 n, Nat.add_assoc]

def counted (f : Frame) := walk 65536 ∅ f 0 []

theorem counted_iff (f g : Frame) (n : Nat) (ws : Writes) :
    counted f = some (g,n,ws) ↔ Block f n g ws := by
  constructor
  · intro h
    obtain ⟨t, bs, b, rfl, rfl⟩ := walk_sound 65536 ∅ f 0 [] h
    simpa using b
  · intro h
    simpa [counted] using walk_complete h 65536 ∅ 0 [] (by simp)

theorem block_iff (f : Frame) (a : ReturnTo) (w : Stdin) (ws : Writes) (c : UInt32) (n : Nat) :
    Finishes n (f.restore (.evaluating a)) w ⟨ws, c⟩ ↔
      ∃ g t bs m r, counted f = some (g,t,bs) ∧ n = t+m ∧ ws = bs ++ r ∧
        Finishes m (g.restore (.console (returnConsole g a))) w ⟨r, c⟩ := by
  simp only [counted_iff]
  constructor
  · intro h
    induction n generalizing f ws with
    | zero => exact h.elim
    | succ n ih =>
      obtain ⟨r, rfl, hnext⟩ := (one n f a w ws c).mp h
      cases b : f.tick.brk <;> simp only [Tick.resume, b, Bool.false_eq_true, ↓reduceIte] at hnext
      · obtain ⟨g,t,bs,m,r',hb,rfl,rfl,hr⟩ := ih _ _ hnext
        exact ⟨_,_,_,_,_, .more b hb, (Nat.succ_add ..).symm, (List.append_assoc ..).symm, hr⟩
      · exact ⟨_,_,_,_,_, .last b, by omega, rfl, hnext⟩
  · rintro ⟨g,t,bs,m,r,h,rfl,rfl,hr⟩
    induction h with
    | last b =>
      rw [Nat.add_comm]
      exact (one ..).mpr ⟨r, rfl, by simpa [Tick.resume,b]⟩
    | more b _ ih =>
      rw [Nat.succ_add]
      exact (one ..).mpr ⟨_, List.append_assoc .., by simpa [Tick.resume,b] using ih hr⟩

private def Marked (p : Emit Q) := ∃ n ws, Annotates p.2 n ws

private theorem Marked.feed (p : Emit Q) (k : Q → Emit R) (a : Marked p)
    (b : Marked (k p.1)) : Marked (feed p k) := by
  obtain ⟨_, _, h₁⟩ := a
  obtain ⟨_, _, h₂⟩ := b
  exact ⟨_, _, h₁.append h₂⟩

/-- A continuation is run with the unspent time and unemitted writes. -/
private def Spends (p : Emit Q) (d : Q → Nat → Writes → Prop) (n : Nat) (ws : Writes) :=
  ∃ t pre m rest, Annotates p.2 t pre ∧ n = t+m ∧ ws = pre ++ rest ∧ d p.1 m rest

private theorem Spends.known (p : Emit Q) (h : Annotates p.2 t pre)
    (d : Q → Nat → Writes → Prop) (n : Nat) (ws : Writes) :
    Spends p d n ws ↔ ∃ m r, n = t+m ∧ ws = pre ++ r ∧ d p.1 m r := by
  constructor
  · rintro ⟨_, _, m, r, ann, rest⟩
    obtain ⟨rfl, rfl⟩ := ann.unique h
    exact ⟨m, r, rest⟩
  · rintro ⟨_, _, rest⟩
    exact ⟨_, _, _, _, h, rest⟩

@[simp] private theorem Spends.pure (q : Q) (d : Q → Nat → Writes → Prop)
    (n : Nat) (ws : Writes) : Spends (q,[]) d n ws ↔ d q n ws := by
  rw [Spends.known _ Annotates.nil]
  simp

private theorem Spends.feed_iff (p : Emit Q) (k : Q → Emit R) (a : Marked p)
    (d : R → Nat → Writes → Prop) (n : Nat) (ws : Writes) :
    Spends (feed p k) d n ws ↔ Spends p (fun q => Spends (k q) d) n ws := by
  obtain ⟨t, pre, h⟩ := a
  rw [Spends.known p h]
  simp only [Spends, feed, h.append_iff]
  constructor
  · rintro ⟨_,_,m,r,⟨u,bs,ann,rfl,rfl⟩,rfl,rfl,hr⟩
    exact ⟨u+m, bs++r, Nat.add_assoc .., List.append_assoc .., _, _, m, r, ann, rfl, rfl, hr⟩
  · rintro ⟨_,_,rfl,rfl,_,_,m,r,ann,rfl,rfl,hr⟩
    exact ⟨_, _, m, r, ⟨_,_,ann,rfl,rfl⟩, (Nat.add_assoc ..).symm, (List.append_assoc ..).symm, hr⟩

private def charge (p : Emit Cursor) : Emit Cursor := (p.1, markTick :: p.2)

private theorem Marked.charge {p : Emit Cursor} (a : Marked p) : Marked (charge p) := by
  obtain ⟨_, _, h⟩ := a
  exact ⟨_, _, .tick h⟩

private theorem Spends.charge (p : Emit Cursor) (d : Cursor → Nat → Writes → Prop)
    (n : Nat) (ws : Writes) :
    Spends (charge p) d n ws ↔ ∃ m, n = m+1 ∧ Spends p d m ws := by
  constructor
  · rintro ⟨_,_,m,r,ann,rfl,rfl,hr⟩
    cases ann with
    | tick h => exact ⟨_, Nat.succ_add .., _, _, m, r, h, rfl, rfl, hr⟩
  · rintro ⟨_,rfl,_,_,m,r,ann,rfl,rfl,hr⟩
    exact ⟨_,_,m,r,.tick ann,(Nat.succ_add ..).symm,rfl,hr⟩

private theorem step_iff {s t : Host.State} (h : s.next = some (.step t)) :
    Finishes n s w ⟨ws, c⟩ ↔ ∃ m, n = m+1 ∧ Finishes m t w ⟨ws, c⟩ := by
  cases n <;> simp [Finishes,h]

private def At (after : Bool → Console) (w : Stdin) (c : UInt32)
    (q : Cursor) (n : Nat) (ws : Writes) : Prop :=
  match q with
  | none => False
  | some (f,done,skip) =>
    Finishes n (f.restore (.console (if done then .done else after skip))) w ⟨ws, c⟩

private def invoke (f : Frame) (done : Frame → Bool) : Emit Cursor :=
  match counted f with
  | none => (none, [])
  | some (g,t,bs) => (some (g, done g, false), pack t bs)

private theorem invoke_marked (f : Frame) (done : Frame → Bool) : Marked (invoke f done) := by
  unfold invoke
  split
  · exact ⟨_, _, .nil⟩
  · exact ⟨_, _, Annotates.pack ..⟩

private theorem invoke_iff (f : Frame) (a : ReturnTo) (w : Stdin) (c : UInt32)
    (done : Frame → Bool) (after : Bool → Console)
    (h : ∀ g, (if done g then .done else after false) = returnConsole g a)
    (n : Nat) (ws : Writes) :
    Finishes n (f.restore (.evaluating a)) w ⟨ws, c⟩ ↔
      Spends (invoke f done) (At after w c) n ws := by
  rw [block_iff, invoke]
  generalize counted f = p
  rcases p with (_ | ⟨g,t,bs⟩)
  · simp [At]
  · rw [Spends.known _ (Annotates.pack t bs)]
    simp [At,h]

private def deliver (f : Frame) (v k : Byte) : Emit Cursor :=
  let t := Frame.capture (((f.restore (.console .done)).write Port.Console.read v).write
    Port.Console.type k)
  charge <| if f.consoleVector == 0 then (ready t, [])
    else invoke { t with vm.pc := f.consoleVector } (fun _ => false)

private theorem deliver_marked (f : Frame) (v k : Byte) : Marked (deliver f v k) := by
  apply Marked.charge
  split
  · exact ⟨_, _, .nil⟩
  · exact invoke_marked ..

private theorem deliver_iff (f : Frame) (v k : Byte) (a : Bool → Console)
    (w : Stdin) (c : UInt32) (n : Nat) (ws : Writes) :
    Finishes n (f.restore (.delivering v k (a false))) w ⟨ws, c⟩ ↔
      Spends (deliver f v k) (At a w c) n ws := by
  let t := Frame.capture (((f.restore (.console .done)).write Port.Console.read v).write
    Port.Console.type k)
  unfold deliver
  rw [Spends.charge]
  by_cases h : (f.consoleVector == 0) = true
  · rw [if_pos h, step_iff (t := t.restore (.console (a false))) (by
      simp only [Host.State.next, Host.State.write, Frame.restore, h, ↓reduceIte]
      rfl)]
    simp only [Spends.pure]
    rfl
  · rw [if_neg h, step_iff (t := { t with vm.pc := f.consoleVector }.restore
        (.evaluating (.console (a false)))) (by
      simp only [Host.State.next, Host.State.write, Frame.restore, h]
      rfl)]
    exact exists_congr fun m => and_congr_right fun _ =>
      invoke_iff _ _ _ _ _ _ (fun _ => rfl) m ws

/-- Selecting a byte and delivering it are separate ticks. Once an argument
is skipped, the selecting tick belongs to the separator, regardless of how
many bytes remain in the public string. -/
private def argument : Cursor → UInt8 → Emit Cursor
  | some (f,false,skip), b =>
    if !skip && active f && b != 0 then charge (deliver f b.toBitVec 2)
    else (some (f,false,true), [])
  | q, _ => (q, [])

private def separator : Cursor → Bool → Emit Cursor
  | some (f,false,_), last => charge (deliver f 10 (if last then 4 else 3))
  | q, _ => (q, [])

private def boot (rom : Rom) (args : Bool) : Emit Cursor :=
  invoke (Frame.capture (initialState rom.val (if args then [""] else [])))
    (fun f => f.consoleVector == 0)

private theorem argument_marked (q : Cursor) (b : UInt8) : Marked (argument q b) := by
  rcases q with (_|⟨f,(_|_),skip⟩) <;> simp only [argument]
  · exact ⟨_, _, .nil⟩
  · split
    · exact (deliver_marked ..).charge
    · exact ⟨_, _, .nil⟩
  · exact ⟨_, _, .nil⟩

private theorem separator_marked (q : Cursor) (last : Bool) : Marked (separator q last) := by
  rcases q with (_|⟨f,(_|_),skip⟩)
  · exact ⟨_, _, .nil⟩
  · exact (deliver_marked ..).charge
  · exact ⟨_, _, .nil⟩

private theorem bytes_marked (q : Cursor) (bs : Stdin) : Marked (scan argument q bs) := by
  induction bs generalizing q with
  | nil => exact ⟨_, _, .nil⟩
  | cons b _ ih => exact Marked.feed _ _ (argument_marked q b) (ih _)

private def work (bs : Stdin) (args : List String) (skip : Bool) :=
  Console.argument (if skip then [] else bs) args

private theorem arg_iff (q : Cursor) (b : UInt8) (bs : Stdin) (args : List String)
    (w : Stdin) (c : UInt32) (n : Nat) (ws : Writes) :
    At (work (b::bs) args) w c q n ws ↔
      Spends (argument q b) (At (work bs args) w c) n ws := by
  rcases q with (_|⟨f,(_|_),(_|_)⟩) <;>
    simp only [argument, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Spends.pure, At]
  all_goals try rfl
  by_cases h : (active f && b != 0) = true
  · rw [if_pos h, Spends.charge, step_iff (t := f.restore (.delivering b.toBitVec 2
        (work bs args false))) (by
      unfold active at h
      simp only [work, Host.State.next, Frame.restore, Host.State.read,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [if_pos h])]
    exact exists_congr fun m => and_congr_right fun _ => deliver_iff ..
  · rw [if_neg h, Spends.pure]
    unfold active at h
    cases n with
    | zero => rfl
    | succ =>
      simp only [At, Bool.false_eq_true, ↓reduceIte, work, Finishes, Host.State.next,
        Frame.restore, Host.State.read] at h ⊢
      simp only [h, Bool.false_eq_true, ↓reduceIte]

private def argsWork : List String → Bool → Console
  | [], _ => .input
  | a :: args, skip => work a.toUTF8.data.toList args skip

private theorem sep_iff (q : Cursor) (args : List String) (w : Stdin)
    (c : UInt32) (n : Nat) (ws : Writes) :
    At (work [] args) w c q n ws ↔
      Spends (separator q args.isEmpty) (At (argsWork args) w c) n ws := by
  rcases q with (_|⟨f,(_|_),skip⟩) <;> simp only [separator, Spends.pure, At]
  all_goals try rfl
  simp only [work, ite_self, Bool.false_eq_true, ↓reduceIte]
  rw [Spends.charge, step_iff (t := f.restore (.delivering 10 (if args.isEmpty then 4 else 3)
      (argsWork args false))) (by cases args <;> rfl)]
  exact exists_congr fun m => and_congr_right fun _ => deliver_iff ..

private theorem bytes_iff (q : Cursor) (bs : Stdin) (args : List String)
    (w : Stdin) (c : UInt32) (n : Nat) (ws : Writes) :
    At (work bs args) w c q n ws ↔
      Spends (scan argument q bs) (At (work [] args) w c) n ws := by
  induction bs generalizing q n ws with
  | nil => simp [scan]
  | cons b bs ih =>
    rw [arg_iff, scan, Spends.feed_iff _ _ (argument_marked q b)]
    simp only [Spends, ih]

end Prefix

open Prefix

def timedReader : Reader Cursor := ⟨Prefix.boot, Prefix.argument, Prefix.separator⟩

namespace Prefix

private theorem args_iff (q : Cursor) (args : List String) (w : Stdin)
    (c : UInt32) (n : Nat) (ws : Writes) :
    At (argsWork args) w c q n ws ↔
      Spends (timedReader.args q args) (At (fun _ => .input) w c) n ws := by
  induction args generalizing q n ws with
  | nil => rw [Reader.args, Spends.pure]; rfl
  | cons a args ih =>
    change At (work a.toUTF8.data.toList args) w c q n ws ↔ _
    rw [bytes_iff, Reader.args, show timedReader.arg = argument from rfl,
      show timedReader.sep = separator from rfl, Spends.feed_iff _ _ (bytes_marked ..)]
    apply iff_of_eq
    congr 1
    funext t m ys
    apply propext
    rw [sep_iff, Spends.feed_iff _ _ (separator_marked ..)]
    simp only [Spends, ih]

private theorem args_marked (q : Cursor) (args : List String) :
    Marked (timedReader.args q args) := by
  induction args generalizing q with
  | nil => exact ⟨_, _, .nil⟩
  | cons a args ih =>
    rw [Reader.args]
    apply Marked.feed
    · exact bytes_marked ..
    · exact Marked.feed _ _ (separator_marked ..) (ih _)

end Prefix

theorem timed_marked (r : Rom) (args : List String) :
    ∃ t ws, Annotates (timedReader.read r args).2 t ws := by
  change Marked (timedReader.read r args)
  rw [Reader.read]
  exact Marked.feed _ _ (invoke_marked ..) (args_marked ..)

private theorem timed_spends (r : Rom) (args : List String) (w : Stdin)
    (ws : Writes) (c : UInt32) (n : Nat) :
    Finishes n (initialState r.val args) w ⟨ws, c⟩ ↔
      Spends (timedReader.read r args) (At (fun _ => .input) w c) n ws := by
  rw [Reader.read, Spends.feed_iff (timedReader.boot r (!args.isEmpty)) _ (invoke_marked ..)]
  have hargs : (fun q => Spends (timedReader.args q args) (At (fun _ => .input) w c)) =
      At (argsWork args) w c :=
    funext fun q => funext fun m => funext fun ys => propext (args_iff ..).symm
  rw [hargs]
  let f := Frame.capture (initialState r.val args)
  have hf : f.restore (.evaluating (.arguments args)) = initialState r.val args :=
    (Closed.initial ..).restore_capture
  have hboot : timedReader.boot r (!args.isEmpty) =
      invoke f (fun g => g.consoleVector == 0) := by cases args <;> rfl
  rw [hboot, ← hf]
  exact invoke_iff _ _ _ _ _ _ (fun g => by cases args <;> rfl) n ws

/-- Exactly the prefix cost is subtracted from the public deadline.
The residual state still receives the original, unconsumed private input. -/
theorem timed_iff (r : Rom) (args : List String) (w : Stdin) (ws : Writes) (c : UInt32) (n : Nat) :
    Finishes n (initialState r.val args) w ⟨ws, c⟩ ↔
      ∃ t pre rest s m, Annotates (timedReader.read r args).2 t pre ∧ ws = pre ++ rest ∧
        residual (timedReader.read r args).1 = some s ∧ n = t + m ∧ Finishes m s.val w ⟨rest, c⟩ := by
  rw [timed_spends]
  have hat (q : Cursor) (m : Nat) (ys : Writes) :
      At (fun _ => .input) w c q m ys ↔
        ∃ s, residual q = some s ∧ Finishes m s.val w ⟨ys, c⟩ := by
    rcases q with (_|⟨f,d,k⟩) <;> simp [At, residual]
  simp only [Spends, hat]
  constructor
  · rintro ⟨t, pre, m, rest, ann, he, hw, s, hs, hf⟩
    exact ⟨_, _, _, _, _, ann, hw, hs, he, hf⟩
  · rintro ⟨t, pre, rest, s, m, ann, hw, hs, he, hf⟩
    exact ⟨_, _, _, _, ann, he, hw, s, hs, hf⟩

end Uxn.ZK.Interpreter
