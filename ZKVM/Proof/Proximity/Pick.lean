import ZKVM.Proof.Proximity.Schedule
import ZKVM.Proof.Protocol.Verify
import ZKVM.Proof.Protocol.Finish

/-!
Route a statically determined list of requests into private trees.
The same row interpretation is used by the completeness proof and
by the soundness theorem for authenticated answers.
-/
namespace Uxn.ZK.Proof.Proximity
open Protocol RO

def requestAt {l : Nat} (pos : Nat) (i : Merkle.Index l) (a : Answer) :=
  a.position == pos && List.ofFn a.index == List.ofFn i

def lookup {l : Nat} (as : List Answer) (pos : Nat) (i : Merkle.Index l) :=
  (as.find? (requestAt pos i)).map Answer.data

variable {l : Nat} {es : List Entry} {as : List Answer} {d : Bits}
    {pos : Nat} {i : Merkle.Index l}

theorem authenticated (valid : ∀ a ∈ as, Answer.Valid es a) (got : lookup as pos i = some d) :
    ∃ e, es[pos]? = some e ∧ e.rows i = d := by
  obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨e,atIndex,agrees⟩ := valid a (List.mem_of_find?_eq_some hit)
  have ok := List.find?_some hit
  simp only [requestAt,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,eq⟩ := ok
  have size := congrArg List.length eq
  simp only [List.length_ofFn] at size
  subst l
  obtain rfl := List.ofFn_injective eq
  exact ⟨e,atIndex,agrees⟩

def resize {l : Nat} (k : Nat) (i : Merkle.Index l) : Merkle.Index k :=
  fun j => if h : j.val < l then i ⟨j.val,h⟩ else false

theorem resize_same {l : Nat} (i : Merkle.Index l) : resize l i = i := by
  funext j
  simp [resize,j.isLt]

def entry (l : Layer) : Entry :=
  ⟨l.message,fun i => (l.tree.path (resize l.height i)).data⟩

theorem answer_valid {ls : List Layer} (p : Pick ls) :
    Answer.Valid (ls.map entry) p.packet.answer := by
  refine ⟨entry ls[p.position],?_,?_⟩
  · change (ls.map entry)[p.position.val]? = _
    rw [List.getElem?_map,List.getElem?_eq_getElem p.position.isLt]
    rfl
  · simp [entry,Pick.packet,Packet.answer,resize_same]

structure Address where
  position : Nat
  height : Nat
  index : Merkle.Index height

def address {b : Nat} (j : Nat) (i : Position b j) : Address := ⟨j,j+(b+3),i⟩

def Depths (b h : Nat) (ls : List Layer) :=
  ∀ j < h, ∃ l, ls[j]? = some l ∧ l.height = j+1+(b+3)

def Address.pick (ls : List Layer) (a : Address) : Option (Pick ls) :=
  if ok : a.position < ls.length then
    some ⟨⟨a.position,ok⟩,resize ls[a.position].height a.index⟩
  else none

def answers (ls : List Layer) (requests : List Address) :=
  (requests.filterMap (Address.pick ls)).map fun p => p.packet.answer

theorem delivered {ls : List Layer} {requests : List Address} {a : Address} {l : Layer}
    (asked : a ∈ requests) (found : ls[a.position]? = some l) (size : l.height = a.height) :
    (lookup (answers ls requests) a.position a.index).isSome = true := by
  obtain ⟨inRange,rfl⟩ := List.getElem?_eq_some_iff.mp found
  let pick : Pick ls := ⟨⟨a.position,inRange⟩,resize ls[a.position].height a.index⟩
  have included : pick.packet.answer ∈ answers ls requests := by
    apply List.mem_map.mpr
    exact ⟨pick,List.mem_filterMap.mpr ⟨a,asked,by rw [Address.pick,dif_pos inRange]⟩,rfl⟩
  have hit : requestAt a.position a.index pick.packet.answer = true := by
    change (a.position == a.position && List.ofFn (resize ls[a.position].height a.index) ==
      List.ofFn a.index) = true
    rw [size,resize_same]
    simp
  unfold lookup
  cases eq : List.find? _ _ with
  | none => exact ((List.find?_eq_none.mp eq _ included) hit).elim
  | some => rfl

structure Batch where
  final : Layer
  layers : List Layer

def Batch.all (z : Batch) := z.final :: z.layers
def Batch.messages (z : Batch) := z.layers.map Layer.message

end Uxn.ZK.Proof.Proximity
