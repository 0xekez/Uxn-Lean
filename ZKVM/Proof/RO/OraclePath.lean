import ZKVM.Proof.RO.NodeHash

/-! Bottom-up verification. The index is fixed by the caller. The
proof carries one sibling for each level, with no direction flags. -/
namespace Uxn.ZK.Proof.RO.Merkle

abbrev Index (h : Nat) := Fin h → Bool

inductive Path : Nat → Type where
  | leaf (data : Bits) : Path 0
  | next {h : Nat} (child : Path h) (sibling : Bits) : Path (h+1)

def Path.data : {h : Nat} → Path h → Bits
  | _, .leaf x => x
  | _, .next child _ => child.data

def join (right : Bool) (child sibling : Bits) :=
  if right then Node.branch sibling child else Node.branch child sibling

def walk (n id : Nat) : {h : Nat} → Index h → Path h → Read Bits
  | _, _, .leaf data => hash n id (.leaf data)
  | _, i, .next child sibling => do
    let d ← walk n id (fun j => i j.succ) child
    hash n id (join (i 0) d sibling)

def Supported (t : History) (n id : Nat) : {h : Nat} → Index h → Path h → Bits → Prop
  | _, _, .leaf data, root => Recorded t n id (.leaf data) root
  | _, i, .next child sibling, root =>
    ∃ d, Supported t n id (fun j => i j.succ) child d ∧
      Recorded t n id (join (i 0) d sibling) root

variable {h n id : Nat} {i : Index h} {p q : Path h} {d : Bits}

theorem Supported.extend {a b : Oracle} (seen : Supported a.table n id i p d)
    (ext : Extends a b) : Supported b.table n id i p d := by
  induction p generalizing d with
  | leaf => exact Recorded.extend seen ext
  | next child sibling ih =>
    obtain ⟨inner,below,above⟩ := seen
    exact ⟨inner,ih below,above.extend ext⟩

theorem walk_reads (n id : Nat) (i : Index h) (p : Path h) :
    Reads ((h+1)*n) (walk n id i p) := by
  induction p with
  | leaf => rw [Nat.zero_add,Nat.one_mul]; exact Block.digest_reads _ _
  | next child sibling ih =>
    rw [walk,Nat.succ_mul]
    exact (ih _).bind fun _ => Block.digest_reads _ _

theorem supported (n id : Nat) (i : Index h) (p : Path h) (a : Oracle) :
    Supported (walk n id i p a).2.table n id i p (walk n id i p a).1 := by
  induction p with
  | leaf => exact recorded ..
  | next child sibling ih =>
    let j := fun k => i (Fin.succ k)
    let below := walk n id j child a
    let node := join (i 0) below.1 sibling
    have ext := ((Block.digest_reads n (frame n id node)).stable below.2).1
    exact ⟨below.1,(ih j).extend ext,recorded n id node below.2⟩

private theorem join_inj {side : Bool} {a b c d : Bits} (same : join side a b = join side c d) :
    a = c ∧ b = d := by
  cases side <;> simp [join] at same <;> simp [same]

theorem Supported.unique {t : History} (left : Supported t n id i p d)
    (right : Supported t n id i q d) (clean : ¬ Block.Collision n t) : p = q := by
  induction p generalizing d with
  | leaf data =>
    cases q with
    | leaf other =>
      have eq := Recorded.unique left right clean
      cases eq
      rfl
  | next child sibling ih =>
    cases q with
    | next child' sibling' =>
      obtain ⟨x,hx,a⟩ := left
      obtain ⟨y,hy,b⟩ := right
      obtain ⟨rfl,rfl⟩ := join_inj (a.unique b clean)
      exact congrArg (Path.next · sibling) (ih hx hy)

end Uxn.ZK.Proof.RO.Merkle
