import ZKVM.Proof.Universal.Runtime
import ZKVM.Proof.Universal.Prior

/-! A compact random oracle journal. Keys share a deferred frame across
all bits of a digest. The cached hash is only an index. Equality always
compares entire frames, including when two hashes agree. Expanding the
journal recovers the original oracle, in order, even on inputs which
already contain duplicate queries. -/
namespace Uxn.ZK.Proof.Universal.Journal
open RO

private def skip (bs : Bits) := (bs.dropWhile id).tail

private theorem skip_tag (n : Nat) (s : Bits) : skip (Code.bits n ++ s) = s := by
  change skip (List.replicate n true ++ [false] ++ s) = s
  rw [skip,List.append_assoc,List.dropWhile_append_of_pos (by simp)]
  rfl

private theorem tag_size (n : Nat) (s : Bits) :
    ((Code.bits n ++ s).takeWhile id).length = n := by
  change ((List.replicate n true ++ [false] ++ s).takeWhile id).length = n
  rw [List.append_assoc,List.takeWhile_append_of_pos (by simp)]
  simp

def leafIndex (tree : Nat) (data : Bits) : UInt64 :=
  Hashable.hash (tree,data.take 640)

open private Merkle.header from ZKVM.Proof.RO.NodeHash in
/-- Skip the variable-width Merkle tags before sampling leaf bits.
Even a long unary digest width leaves all 640 payload bits available.
Branches and Fiat–Shamir messages are indexed in full. Frame equality
always checks the entire encoding on a possible hit. -/
def bucket (bs : Bits) : UInt64 :=
  if bs.head? == some true then Hashable.hash bs else
  let tree := skip (bs.drop Merkle.header.length)
  let node := skip tree
  if node.head? == some false then leafIndex (tree.takeWhile id).length node.tail
  else Hashable.hash bs

open private Merkle.header from ZKVM.Proof.RO.NodeHash in
theorem bucket_leaf (n tree : Nat) (data : Bits) :
    bucket (Merkle.frame n tree (.leaf data)) = leafIndex tree data := by
  have first : (Merkle.frame n tree (.leaf data)).head? = some false := rfl
  simp only [bucket,first,show (some false == some true) = false from rfl,
    Bool.false_eq_true,if_false]
  simp only [Merkle.frame,List.append_assoc,List.drop_left,skip_tag,tag_size,Merkle.Node.encode]
  rfl

structure Frame where
  get : Unit → Bits
  fingerprint : UInt64
  correct : fingerprint = bucket (get ())

@[noinline] def frame (f : Unit → Bits) : Frame := ⟨f,bucket (f ()),rfl⟩

instance : Hashable Frame := ⟨Frame.fingerprint⟩
instance : BEq Frame := ⟨fun a b => a.fingerprint == b.fingerprint && a.get () == b.get ()⟩
instance : LawfulBEq Frame where
  rfl := by intro a; exact Bool.and_eq_true _ _ |>.mpr ⟨BEq.rfl,BEq.rfl⟩
  eq_of_beq := by
    rintro ⟨a,x,rfl⟩ ⟨b,y,rfl⟩ eq
    have same : a = b := by
      funext u
      cases u
      exact eq_of_beq ((Bool.and_eq_true _ _).mp eq).2
    rw [same]

abbrev Address := Nat × Frame
def expand (a : Address) := key (a.2.get ()) a.1

theorem injective : Function.Injective expand := by
  rintro ⟨i,⟨a,_,rfl⟩⟩ ⟨j,⟨b,_,rfl⟩⟩ h
  obtain ⟨rfl,eq⟩ := key_injective h
  have same : a = b := by
    funext u
    cases u
    exact eq
  rw [same]

abbrev Log := List (Address × Bool)
abbrev Cache := Std.HashMap Address Bool

def Agrees (m : Cache) (t : Log) := ∀ k : Address, m[k]? = t.lookup k

theorem Agrees.push {m : Cache} {t : Log} (h : Agrees m t) (k : Address) (v : Bool) :
    Agrees (m.insert k v) ((k,v)::t) := by
  intro j
  rw [Std.HashMap.getElem?_insert,h,List.lookup_cons]
  by_cases eq : k = j
  · simp [eq]
  · simp [eq,beq_eq_false_iff_ne.mpr (Ne.symm eq)]

def history (t : Log) (prior : History) : History :=
  t.map (fun p => (expand p.1,p.2)) ++ prior

theorem history_lookup (t : Log) (prior : History) (k : Address) :
    (history t prior).lookup (expand k) =
      match t.lookup k with
      | some b => some b
      | none => prior.lookup (expand k) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    change (((expand a,b)::history t prior).lookup (expand k)) = _
    have eq : (expand k == expand a) = (k == a) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,injective.eq_iff]
    simp only [List.lookup_cons,ih,eq]
    cases k == a <;> rfl

def Settled (h : History) (a : Address) (v : Bits) : Prop :=
  ∀ g : Oracle, (∀ k b, h.lookup k = some b → g.table.lookup k = some b) →
    Block.digest a.1 (a.2.get ()) g = (v,g)

structure State where
  tape : Coins
  used : Nat
  prior : History
  original : Prior.Index
  initial : original = Prior.index prior
  log : Log
  keys : Cache
  ok : Agrees keys log
  groups : Std.HashMap Address Bits
  valid : ∀ a v, groups[a]? = some v → Settled (history log prior) a v

def State.oracle (s : State) : Oracle :=
  ⟨fun i => s.tape (i+s.used), history s.log s.prior⟩

def start (g : Oracle) : State :=
  ⟨g.tape,0,g.table,Prior.index g.table,rfl,[],∅,
   (fun _ => Std.HashMap.getElem?_empty),∅,by simp⟩

def lookupPage (s : State) (a : Address) (page : Prior.Reader) :=
  match s.keys[a]? with
  | some b => some b
  | none => page.get a.1

def lookup (s : State) (a : Address) :=
  lookupPage s a (Prior.page s.original a.2.get)

theorem lookup_eq (s : State) (a : Address) :
    lookup s a = s.oracle.table.lookup (expand a) := by
  rw [lookup,lookupPage,s.ok a,s.initial,Prior.page_eq,State.oracle,history_lookup]
  rfl

def push (s : State) (k : Address) (b : Bool) (miss : lookup s k = none) : State :=
  ⟨s.tape,s.used+1,s.prior,s.original,s.initial,(k,b)::s.log,s.keys.insert k b,
   Agrees.push s.ok k b,s.groups,by
    intro a v known g ext
    apply s.valid a v known g
    intro key value old
    apply ext
    have ne : key ≠ expand k := by
      intro eq
      rw [eq] at old
      rw [lookup_eq] at miss
      cases miss.symm.trans old
    change (((expand k,b)::history s.log s.prior).lookup key) = some value
    rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    exact old⟩

def save (s : State) (a : Address) (v : Bits) (done : Settled s.oracle.table a v) : State :=
  {s with groups := s.groups.insert a v
          valid := by
            intro j w known
            rw [Std.HashMap.getElem?_insert] at known
            split at known
            · rename_i same
              obtain rfl := eq_of_beq same
              obtain rfl := Option.some.inj known
              exact done
            · exact s.valid j w known }

end Uxn.ZK.Proof.Universal.Journal
