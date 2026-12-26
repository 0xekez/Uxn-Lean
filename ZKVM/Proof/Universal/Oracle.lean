import ZKVM.Proof.Universal.Journal
import ZKVM.Proof.Universal.Coordinate

/-! Indexed read-only oracle shared across the three STARK commitments
and all FRI layers. In a leaf the witness table is retained by reference.
Only opened rows need to survive as bit lists in the receipt. -/
namespace Uxn.ZK.Proof.Universal

/-- A compact oracle computation preserves both its answer and the entire
oracle state observed by the next computation. -/
def Refines {S : Type} (view : S → Oracle) (f : StateM S α) (spec : RO.Read α) :=
  ∀ s, ((f s).1, view (f s).2) = spec (view s)

theorem Refines.bind {S : Type} {view : S → Oracle} {f : StateM S α} {g : RO.Read α}
    {p : α → StateM S β} {q : α → RO.Read β} (h : Refines view f g)
    (next : ∀ x, Refines view (p x) (q x)) : Refines view (f >>= p) (g >>= q) := by
  intro s
  change _ = q (g (view s)).1 (g (view s)).2
  rw [← h]
  exact next _ _

namespace Stream
open RO Protocol Journal

abbrev Run := StateM Journal.State
abbrev start := Journal.start

def bit (k : Address) : Run Bool := fun s =>
  match miss : Journal.lookup s k with
  | some b => (b,s)
  | none =>
    let b := s.tape s.used
    (b,Journal.push s k b miss)

abbrev Same (fast : Run α) (spec : RO.Read α) :=
  Refines Journal.State.oracle fast spec

theorem pure_eq (x : α) : Same (pure x) (pure x) := fun _ => rfl

theorem bit_eq (k : Address) : Same (bit k) (RO.bit (expand k)) := by
  intro s
  unfold bit
  split
  · rename_i b h
    simp only [h,RO.bit,Oracle.answer,← lookup_eq]
  · rename_i h
    simp only [h,RO.bit,Oracle.answer,← lookup_eq]
    simp only [Option.getD_none,Journal.push,Journal.State.oracle,Function.comp_def, Nat.zero_add,
      Nat.succ_add, Nat.add_succ]
    rfl

def collect : List Address → Bits → Run Bits
  | [], acc => pure acc.reverse
  | k :: ks, acc => do
    let b ← bit k
    collect ks (b::acc)

theorem collect_eq (ks : List Address) (acc : Bits) :
    Same (collect ks acc) (do
      let bs ← Batch.ask (ks.map expand)
      return acc.reverse ++ bs) := by
  induction ks generalizing acc with
  | nil => intro s; simp [collect,Batch.ask,bind,pure,StateT.bind,StateT.pure]
  | cons k ks ih =>
    have eq := (bit_eq k).bind (p := fun b => collect ks (b::acc))
      (q := fun b => do
        let bs ← Batch.ask (ks.map expand)
        return (b::acc).reverse ++ bs) (fun b => ih _)
    intro s
    rw [collect]
    refine (eq s).trans ?_
    simp [List.map_cons,Batch.ask,bind,pure,StateT.bind,StateT.pure]
    cases RO.bit (expand k) s.oracle with
    | mk a t => cases Batch.ask (ks.map expand) t; rfl

/-- The initial history is immutable. Resolve its page once per
digest, even when the verifier is given a raw external history. -/
private def pageStep (a : Frame) (j : Nat) (page : Prior.Reader)
    (s : Journal.State) (ok : page = Prior.page s.original a.get) :
    {z : Bool × Journal.State // z.2.original = s.original} :=
  match miss : lookupPage s (j,a) page with
  | some b => ⟨(b,s),rfl⟩
  | none =>
    let b := s.tape s.used
    ⟨(b,Journal.push s (j,a) b (by rw [lookup,← ok]; exact miss)),rfl⟩

private theorem pageStep_eq (a : Frame) (j : Nat) (s : Journal.State) :
    (pageStep a j (Prior.page s.original a.get) s rfl).val = bit (j,a) s := by
  simp only [pageStep,bit,lookup]
  split <;> rfl

private def fromPage (a : Frame) (page : Prior.Reader) :
    List Nat → Bits → (s : Journal.State) → page = Prior.page s.original a.get →
      Bits × Journal.State
  | [], acc, s, _ => (acc.reverse,s)
  | j::js, acc, s, ok =>
    let step := pageStep a j page s ok
    fromPage a page js (step.val.1::acc) step.val.2 (by rw [step.property]; exact ok)

private theorem fromPage_eq (a : Frame) (page : Prior.Reader) (js : List Nat) (acc : Bits)
    (s : Journal.State) (ok : page = Prior.page s.original a.get) :
    fromPage a page js acc s ok = collect (js.map (fun j => (j,a))) acc s := by
  induction js generalizing s acc with
  | nil => rfl
  | cons j js ih =>
    let z := pageStep a j page s ok
    have step := ih (z.val.1::acc) z.val.2 (by rw [z.property]; exact ok)
    refine step.trans ?_
    have eq : z.val = bit (j,a) s := by
      subst page
      exact pageStep_eq _ _ _
    rw [eq,List.map_cons,collect]
    rfl

def fetch (n : Nat) (a : Frame) : Run Bits := fun s =>
  fromPage a (Prior.page s.original a.get) (List.range n) [] s rfl

theorem fetch_eq (n : Nat) (a : Frame) :
    fetch n a = collect ((List.range n).map (fun i => (i,a))) [] := by
  funext s
  exact fromPage_eq _ _ _ _ _ rfl

def request (n : Nat) (data : Unit → Bits) : Run Bits :=
  fetch n (Journal.frame data)

theorem request_eq (n : Nat) (data : Unit → Bits) :
    Same (request n data) (Block.digest n (data ())) := by
  rw [request,fetch_eq]
  have equal : (((List.range n).map (fun i => (i,Journal.frame data))).map expand) =
      Batch.requests (data ()) 0 n := by
    simp [Batch.requests,Function.comp_def,expand,Journal.frame]
  intro s
  have eq := collect_eq ((List.range n).map (fun i => (i,Journal.frame data))) [] s
  rw [equal] at eq
  exact eq

theorem settled (n : Nat) (data : Unit → Bits) (s : Journal.State) :
    Settled (request n data s).2.oracle.table (n,Journal.frame data) (request n data s).1 := by
  intro g ext
  have stable := (Block.digest_reads n (data ())).stable
  have eq := stable s.oracle
  rw [← request_eq n data s] at eq
  exact eq.2 g ext

/-- The verifier may ask for every challenge bit a second time.
Confirm equality of the whole frame once for the whole digest. -/
def delayed (n : Nat) (data : Unit → Bits) : Run Bits := fun s =>
  let k := (n,Journal.frame data)
  match s.groups[k]? with
  | some v => (v,s)
  | none =>
    let r := request n data s
    (r.1,save r.2 k r.1 (settled n data s))

theorem delayed_eq (n : Nat) (data : Unit → Bits) :
    Same (delayed n data) (Block.digest n (data ())) := by
  intro s
  cases hit : s.groups[(n,Journal.frame data)]? with
  | none =>
    simp only [delayed,hit]
    exact request_eq n data s
  | some v =>
    simp only [delayed,hit]
    exact (s.valid _ _ hit s.oracle (fun _ _ e => e)).symm

def digest (n : Nat) (data : Bits) := delayed n (fun _ => data)

theorem digest_eq (n : Nat) (data : Bits) : Same (digest n data) (Block.digest n data) :=
  delayed_eq n _

@[noinline] def leaf (n id : Nat) (rows : Merkle.Index 0 → Bits) : Run (Merkle.Tree 0) := do
  let root ← delayed n (fun _ => Merkle.frame n id (.leaf (rows Fin.elim0)))
  return ⟨root,fun _ => .leaf (rows Fin.elim0)⟩

def build (n id : Nat) : (h : Nat) → (Merkle.Index h → Bits) → Run (Merkle.Tree h)
  | 0, rows => leaf n id rows
  | h+1, rows => do
    let a ← build n id h (fun i => rows (prepend false i))
    let b ← build n id h (fun i => rows (prepend true i))
    return Merkle.parent a b (← digest n (Merkle.frame n id (.branch a.root b.root)))

theorem build_eq (n id h : Nat) (rows : Merkle.Index h → Bits) :
    Same (build n id h rows) (Merkle.build n id h rows) := by
  induction h with
  | zero =>
    rw [build,leaf,Merkle.build]
    exact (delayed_eq _ _).bind fun _ => pure_eq _
  | succ h ih =>
    rw [build,Merkle.build]
    simp only [prepend_eq]
    exact (ih _).bind fun _ => (ih _).bind fun _ => (digest_eq _ _).bind fun _ => pure_eq _

def send (n : Nat) (ls : List Layer) (d : Draft) : Run Layer := do
  let t ← build (3*n) d.id d.height d.rows
  let c : Commit := ⟨d.data,t.root,d.extra⟩
  let reply ← digest (c.width n) (Protocol.frame n c (ls.map Layer.message))
  return ⟨d.height,d.id,t,d.data,d.extra,reply⟩

theorem send_eq (n : Nat) (ls : List Layer) (d : Draft) :
    Same (send n ls d) (Protocol.send n ls d) :=
  (build_eq _ _ _ _).bind fun _ => (digest_eq _ _).bind fun _ => pure_eq _

end Stream
end Uxn.ZK.Proof.Universal
