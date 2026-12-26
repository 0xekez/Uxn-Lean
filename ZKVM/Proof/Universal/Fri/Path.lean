import ZKVM.Proof.Universal.Fri.Answers

/-!
A path opens both siblings at each level, once. Returning the scalar
at the incoming position allows the next level to use it directly.
The slot equivalence determines the projection and which sibling to
return. At height zero the value is the public terminal constant.
-/
namespace Uxn.ZK.Proof.Universal.Fri
open Proximity Protocol
variable {f : Binary} {n p h j : Nat}

@[macro_inline] def cached (f : Binary) (ms : Prefix) : Nat → f.K :=
  let zs := (ms.map (fun m => read f m.reply)).toArray
  fun j => zs[j]?.getD (read f [])

theorem scalars_eq : scalars = cached := by
  funext f ms j
  simp only [scalars,cached,List.getElem?_toArray,List.getElem?_map]
  cases ms[j]? <;> rfl

private theorem cell {xs : Entries} {e : Protocol.Entry} {get : Fetch} {i : Point (j+1)}
    {d : Bits} (ok : Valid (e::xs) get) (hit : get (address (j+1) i) = some d) :
    read f d = words f xs e.message.commit (j+1) i := by
  obtain ⟨l,found,eq⟩ := ok _ _ hit
  change xs[j]? = some l at found
  rw [words,found]
  exact congrArg (read f) eq.symm

private theorem choose_slot {I J : Type} {x : I → f.K} {y : J → f.K}
    (s : Projection x y) (w : I → f.K) (i : I) :
    (if (s.slots i).2 then w (s.slot (s.slots i).1 true) else w (s.slot (s.slots i).1 false))
      = w i := by
  obtain ⟨⟨k,b⟩,rfl⟩ := s.slots.symm.surjective i
  rw [Equiv.apply_symm_apply]
  cases b <;> rfl

namespace Plan
variable (a : Plan f n p h)

def siblings : ∀ j ≤ h, Point j → List Address
  | 0, _, _ => []
  | j+1, lt, i =>
    let s := a.domain.project j lt
    let k := (s.slots i).1
    address (j+1) (s.slot k false) :: address (j+1) (s.slot k true) ::
      siblings j (Nat.le_of_succ_le lt) k

def descend (c : Commit) (z : Nat → f.K) (get : Fetch) : ∀ j ≤ h, Point j → Option f.K
  | 0, _, _ => some (read f c.data)
  | j+1, lt, i => do
    let s := a.domain.project j lt
    let k := (s.slots i).1
    let low := read f (← get (address (j+1) (s.slot k false)))
    let high := read f (← get (address (j+1) (s.slot k true)))
    let v ← descend c z get j (Nat.le_of_succ_le lt) k
    if s.interpolate k low high (z j) = v then
      return if (s.slots i).2 then high else low
    else none

private theorem covered_cons {get : Fetch} {u : Address} {qs : List Address} :
    Covered get (u::qs) ↔ (get u).isSome = true ∧ Covered get qs := by
  simp only [Covered,List.forall_mem_cons]

theorem descend_iff {xs : Entries} {e : Protocol.Entry} {get : Fetch}
    (ok : Valid (e::xs) get) (z : Nat → f.K) (j : Nat) (le : j ≤ h)
    (i : Point j) (u : f.K) :
    a.descend e.message.commit z get j le i = some u ↔
      Covered get (a.siblings j le i) ∧
      FriSupport.path a.domain (words f xs e.message.commit) z j le i ∧
      words f xs e.message.commit j i = u := by
  induction j generalizing u with
  | zero => simp [descend,Covered,siblings,FriSupport.path,words]
  | succ j ih =>
    let s := a.domain.project j le
    let k := (s.slots i).1
    let w := words f xs e.message.commit
    have slot := choose_slot s (w (j+1)) i
    rw [descend,siblings,FriSupport.path,covered_cons,covered_cons]
    cases low : get (address (j+1) (s.slot k false)) with
    | none => simp
    | some lo =>
      cases high : get (address (j+1) (s.slot k true)) with
      | none => simp
      | some hi =>
        have left := cell (f := f) ok low
        have right := cell (f := f) ok high
        simp only [w,k,s] at left right slot
        simp only [left,right,Option.bind_eq_bind,Option.bind_some,
          Option.isSome_some,true_and,Projection.local_fold,slot]
        simp only [Option.bind_eq_some_iff,ih]
        simp [and_assoc,and_comm]

end Plan
end Uxn.ZK.Proof.Universal.Fri
