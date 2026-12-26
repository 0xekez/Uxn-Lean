import ZKVM.Proof.Universal.Privacy.Simulator

/-!
A later private tree has a new identifier and a longer message prefix.
Consequently all collisions with previously stored frames arise in
the chooser's original history. No entropy loss is charged to the
intermediate values of the private rows.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Protocol RO
open Uxn.ZK.Proof.View (Clear guesses endings leftChild suffix suffix_leaf Available
    records recorded_at frames_store last_le no_request absent)

variable {n h j : Nat} {t t' : History}

structure Prior (t : History) (j : Nat) (t' : History) : Prop where
  trees : ∀ n id, j ≤ id → ∀ node, Merkle.frame n id node ∈ frames t' →
    Merkle.frame n id node ∈ frames t
  replies : ∀ n c (ms : Prefix), j ≤ ms.length → Protocol.frame n c ms ∈ frames t' →
    Protocol.frame n c ms ∈ frames t

theorem Prior.start (t : History) : Prior t 0 t :=
  ⟨fun _ _ _ _ x => x,fun _ _ _ _ x => x⟩

theorem Prior.next (prev : Prior t j t') (n : Nat) (r : Round)
    (ms : Prefix) (len : ms.length = j) (u : PartialRows h) :
    Prior t (j+1) (r.history n j ms u t') := by
  constructor
  · intro d id le node hit
    simp only [Round.history,frames,List.map_append,List.mem_append] at hit
    rcases hit with request|tree|old
    · exact (Protocol.separated _ _ _ _ _ _ (frames_store request).symm).elim
    · rcases recorded_at tree with ⟨_,_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
        exact (Nat.ne_of_gt le (Merkle.frame_inj eq).2.1).elim
    · exact prev.trees d id (Nat.le_of_succ_le le) node old
  · intro d c xs le hit
    simp only [Round.history,frames,List.map_append,List.mem_append] at hit
    rcases hit with request|tree|old
    · have e : Protocol.frame d c xs = Protocol.frame n (r.msg h).commit ms :=
        frames_store (s := Protocol.frame n (r.msg h).commit ms) (j := 0) (d := r.reply) request
      have eq := (Protocol.frame_injective e).2.2
      rw [eq,len] at le
      omega
    · exact (no_request tree).elim
    · exact prev.replies d c xs (Nat.le_of_succ_le le) old

abbrev Nodes (h : Nat) := Fin (Merkle.nodeCount (h+4))

structure Fresh (n h : Nat) (t : History) (r : Round) (salt : Point h → Bits) : Prop where
  tags : Clear (fun i : Nodes h => r.tags i.val) (guesses n t)
  salts : Clear salt (endings n t)

namespace Fresh
variable {r : Round} {salt : Point h → Bits} (ok : Fresh n h t r salt)
    (prior : Prior t j t')

include ok prior in
theorem available (len : ∀ i, (salt i).length = 3*n) {row : Point h → Bits}
    (encoded : ∀ i, ∃ d, row i = d ++ salt i) :
    Available (3*n) j r.tags 0 row t' := by
  have endLeaf (i) : suffix (3*n) (Merkle.frame (3*n) j (.leaf (row i))) = salt i := by
    obtain ⟨d,eq⟩ := encoded i
    rw [eq]
    exact suffix_leaf (len i) j d
  constructor
  · intro i k eq
    apply ok.salts.1
    rw [← endLeaf i,← endLeaf k,eq]
  · intro i hit
    exact ok.salts.2 i (List.mem_map.mpr ⟨_,prior.trees _ _ le_rfl _ hit,endLeaf i⟩)
  · intro i hi k hk eq
    have li := hi.2
    have lk := hk.2
    rw [Nat.zero_add] at li lk
    exact congrArg Fin.val (ok.tags.1 (a₁ := ⟨i,li⟩) (a₂ := ⟨k,lk⟩) eq)
  · intro p _ hi d hit
    rw [Nat.zero_add] at hi
    apply ok.tags.2 ⟨p,hi⟩
    refine List.mem_append_left _ (List.mem_map.mpr ⟨_,prior.trees _ _ le_rfl _ hit,?_⟩)
    rw [leftChild,Merkle.Node.read_frame]

include ok prior in
theorem request (ms : Prefix) (len : ms.length = j) (u : PartialRows h) :
    Protocol.frame n (r.msg h).commit ms ∉ frames (records (3*n) j r.tags (h+4) 0 u ++ t') := by
  refine absent no_request ?_
  intro hit
  have lt := (last_le 0 (h+4)).2
  rw [Nat.zero_add] at lt
  apply ok.tags.2 ⟨_,lt⟩
  refine List.mem_append_right _ (List.mem_map.mpr ⟨_,prior.replies _ _ _ len.ge hit,?_⟩)
  rw [Protocol.root,Protocol.parse_frame]
  rfl

end Fresh
end Uxn.ZK.Proof.Universal.Privacy
