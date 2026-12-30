import ZKVM.Transparent.Activation

/-! Completeness of digest prefixes at the cuts makes a partial match
an exact match. The earlier transcript fixes every successful opening
and every earlier response used in the step invariant. -/
namespace Uxn.ZK.Proof.Accounting
open RO Protocol

variable {n h id Q : Nat} {g : History} {s d : Bits}

private structure Frozen (n : Nat) (g : History) : Prop where
  pos : 0 < n
  closed : Closed (3*n) g
  unique : ¬ Block.Collision (3*n) g
  trees : Ordered (Merkle.references (root n)) n g

private theorem Frozen.find (f : Frozen n g) (active : s ∈ frames g)
    (name : Merkle.asCoins d ∈ (Merkle.references (root n)).names s)
    {v : Merkle.Node} (seen : Merkle.Recorded g (3*n) id v d) :
    let a := Merkle.frame (3*n) id v
    Merkle.lookupFrame n (Replies.before s g) d = some a ∧ a ∈ frames (Replies.before s g) := by
  have early := f.trees active name seen.answered
  exact ⟨(f.closed.before s active).lookup f.pos f.unique early seen.answered,early⟩

private theorem Frozen.path (f : Frozen n g) (active : s ∈ frames g)
    (name : Merkle.asCoins d ∈ (Merkle.references (root n)).names s)
    {i : Merkle.Index h} {p : Merkle.Path h} (opening : Merkle.Supported g (3*n) id i p d) :
    Merkle.frozen n (Replies.before s g) d i = some p.data := by
  induction p generalizing s d with
  | leaf data =>
    have seen : Merkle.Recorded g (3*n) id (.leaf data) d := opening
    rw [Merkle.frozen,(f.find active name seen).1]
    simp [Merkle.Node.read_frame,Merkle.Path.data]
  | next child sibling ih =>
    obtain ⟨inner,below,above⟩ := opening
    obtain ⟨found,earlier⟩ := f.find active name above
    have older := (first_cut active).past
    have next := ih ((older.map (fun p => frameOf p.1)).subset earlier)
      (Merkle.child_named (root n) (3*n) id (i 0) inner sibling) below
    rw [before_eq older earlier] at next
    rw [Merkle.frozen,found]
    cases side : i 0 <;> simp [side,Merkle.join,Merkle.Node.read_frame,Merkle.Path.data] at next ⊢ <;> exact next

private theorem faithful (f : Frozen n g) (r : Rule n) (ord : Ordered (previous n) n g)
    (safe : ¬ r.replies.Hit n g) : r.Faithful g := by
  intro ms log
  induction ms with
  | nil => exact ⟨r.init,by simp [view]⟩
  | cons m ms ih =>
    have active := log.active f.pos
    have prior : view n (Replies.before (frame n m.commit ms) g) ms = view n g ms := by
      cases ms with
      | nil => rfl
      | cons a rest =>
        apply (view_eq (first_cut active).past _).symm
        have name : Merkle.asCoins a.reply ∈ (previous n).names (frame n m.commit (a::rest)) := by
          simp [previous,parse_frame]
        exact ord active name (fun i lt => answered log.2.1 i (lt.trans_le (a.commit.wide n)))
    obtain ⟨valid,opens⟩ := ih log.2
    rw [view]
    constructor
    · apply (r.step _ m.commit _).choose_spec.2 m.reply log.1.1
      · rw [prior]; exact valid
      · exact r.avoid log safe
    · rw [prior]
      intro e mem
      rcases List.mem_cons.mp mem with rfl|rest
      · intro h id p i path
        have eq : root n (frame n m.commit ms) = m.commit.root := by rw [root,parse_frame]
        change Merkle.Supported _ _ _ _ _ m.commit.root at path
        rw [← eq] at path
        have fixed := f.path active (Merkle.root_named (root n) _) path
        rw [eq] at fixed
        exact congrArg (fun v : Option Bits => v.getD []) fixed
      · exact opens _ rest

/-- Lower the threshold by 2n bits. One unit at the new threshold
covers the entire reference and collision cost. -/
private theorem lower {P : History → Prop} {c : Nat}
    (guard : Guard Q (3*n) c P) (le : c ≤ 2^(2*n)) : Guard Q n 1 P := by
  obtain ⟨w,f,wp,fc,r,ok⟩ := guard
  refine ⟨w*2^(2*n),f,Nat.mul_pos wp (Nat.two_pow_pos _),?_,r,fun g len low => ok g len ?_⟩
  · rw [Nat.mul_one]
    exact fc.trans (Nat.mul_le_mul_left _ le)
  · rwa [Nat.mul_comm w,← Nat.mul_assoc,← Nat.pow_add,
      show n+2*n = 3*n by omega] at low

theorem integrity (r : Rule n) (pos : 0 < n) (small : 5*Q ≤ 2^(2*n)) :
    Guard Q n 2 (fun g => Closed (3*n) g → r.Faithful g) := by
  have order := orderGuard (previous n) pos Q
  have trees := orderGuard (Merkle.references (root n)) pos Q
  have low := lower ((order.and trees).and (distinctGuard pos Q)) (by omega)
  obtain ⟨w,f,wp,fc,z,ok⟩ := low.and (Guard.replies Q r.replies pos)
  refine ⟨w,f,wp,fc,z,fun g len lt closed => ?_⟩
  obtain ⟨⟨⟨ord,paths⟩,uniq⟩,safe⟩ := ok g len lt
  exact faithful ⟨pos,closed,uniq,paths⟩ r ord safe

end Uxn.ZK.Proof.Accounting
