import ZKVM.Proof.Universal.Fri.Prover

/-!
The suffix invariant records the committed top word, the exact earlier
layers, and the fold equation and widths of all layers already sent.
It is deterministic for every initial oracle, including repeated replies.
-/
namespace Uxn.ZK.Proof.Universal.Fri
open Proximity Protocol

variable {f : Binary} {n p h j : Nat}

def table (f : Binary) (z : Batch) := words f (entries z.layers) z.final.commit

private theorem sent_shape (n : Nat) (older : List Layer) (d : Draft) (g : Oracle) :
    (send n older d g).1.height = d.height ∧
    (send n older d g).1.commit.extra = d.extra ∧
    (send n older d g).1.commit.data = d.data := ⟨rfl,rfl,rfl⟩

private theorem stored (n h : Nat) (older : List Layer) (g : Oracle)
    (w : Point j → f.K) :
    let d := draft f n h older.length j w
    word f (entry (send n older d g).1).rows j = w := by
  intro d
  funext i
  change f.read (((send n older d g).1.tree.path (resize (j+3) i)).data) = _
  rw [resize_same]
  exact (congrArg f.read (send_data n g older d i)).trans (f.read_write _)

namespace Plan
variable (a : Plan f n p h)

structure Sent (j : Nat) (older : List Layer) (w : Point j → f.K) (z : Batch) (g : Oracle) : Prop where
  ready : Ready n g z.all
  drop : z.layers.drop j = older
  size : z.layers.length = older.length + j
  top : table f z j = w
  width : z.final.commit.extra = FriSupport.extra n 0 h
  shape : ∀ k < j, ∃ m, z.messages[k]? = some m ∧ m.commit.extra = FriSupport.foldExtra n 0 h
  depths : Depths 0 j z.layers
  folded : ∀ k (lt : k < h), k < j →
    (a.domain.project k lt).fold (table f z (k+1)) (scalars f z.messages k) = table f z k

variable {a} {older : List Layer} {z : Batch} {g : Oracle}

theorem Sent.succ {l : Layer} {w : Point (j+1) → f.K} (lt : j < h)
    (ih : a.Sent j (l::older) ((a.domain.project j lt).fold w (read f l.reply)) z g)
    (depth : l.height = j+1+3) (width : l.commit.extra = FriSupport.foldExtra n 0 h)
    (data : word f (entry l).rows (j+1) = w) :
    a.Sent (j+1) older w z g := by
  have found : z.layers[j]? = some l := by simpa using congrArg List.head? ih.drop
  have top : table f z (j+1) = w := by
    rw [table,words,entries,List.getElem?_map,found]
    exact data
  have msg : z.messages[j]? = some l.message := by simp [Batch.messages,found]
  refine ⟨ih.ready,?_,?_,top,ih.width,?_,?_,?_⟩
  · simpa using congrArg (List.drop 1) ih.drop
  · rw [ih.size,List.length_cons]
    omega
  · intro k below
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ below) with less|rfl
    · exact ih.shape k less
    · exact ⟨_,msg,width⟩
  · intro k below
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ below) with less|rfl
    · exact ih.depths k less
    · exact ⟨_,found,depth⟩
  · intro k le below
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ below) with less|rfl
    · exact ih.folded k le less
    · rw [top,ih.top,scalars,msg]
      rfl

private theorem nextState {α β : Type} (x : RO.Read α) (k : α → RO.Read β) (g : Oracle) :
    (x >>= k) g = k (x g).1 (x g).2 := by
  simp only [bind,StateT.bind]
  cases x g
  rfl

theorem sent (a : Plan f n p h) (j : Nat) (le : j ≤ h)
    (w : Point j → f.K) (ready : Ready n g older)
    (code : w ∈ rs (a.domain.points j) (degree 0 j)) :
    let out := a.emit j le older w g
    a.Sent j older w out.1 out.2 := by
  induction j generalizing older g with
  | zero =>
    let l := send n older (terminalWord f n h older.length w) g
    change a.Sent 0 older w ⟨l.1,older⟩ l.2
    refine ⟨send_ready ready _,rfl,rfl,?_,rfl,by simp,by simp [Depths],by simp⟩
    obtain ⟨q,deg,eq⟩ := code
    funext i
    change f.read (f.write (w (fun _ => false))) = w i
    rw [f.read_write,eq,eq,Polynomial.eq_C_of_natDegree_le_zero deg,
      Polynomial.eval_C,Polynomial.eval_C]
  | succ j ih =>
    simp only [emit,emitWith.eq_2,nextState]
    have ready' := send_ready ready (draft f n h older.length (j+1) w)
    have info := sent_shape n older (draft f n h older.length (j+1) w) g
    have data := stored n h older g w
    dsimp only at data
    generalize send n older (draft f n h older.length (j+1) w) g = l at ready' info data ⊢
    let s := a.domain.project j le
    let next := buffer (s.reduce w (read f l.1.reply))
    have step : next = s.fold w (read f l.1.reply) := by
      rw [show next = _ from buffer_eq _,Projection.reduce_eq]
    have nextCode : next ∈ rs (a.domain.points j) (degree 0 j) := by
      rw [degree_succ] at code
      rw [step]
      exact s.complete code _
    have result := ih (Nat.le_of_succ_le le) next ready' nextCode
    refine Sent.succ (l := l.1) le ?_ info.1 info.2.1 data
    rw [← step]
    exact result

end Plan
end Uxn.ZK.Proof.Universal.Fri
