import ZKVM.Proof.Domain.Symbols

/-!
Eliminate one direction of a binary cube. The first symbol is
the kernel generator. Apply the projection to every remaining
symbol, including any extra points carried alongside the basis.
-/
namespace Uxn.ZK.Proof.Domain
open Arithmetic Compute Proximity

def cut (f : Binary) (x : List f.K) :=
  x.tail.map (Cube.project (x.headD 0))

theorem cut_length (f : Binary) (x : List f.K) :
    (cut f x).length = x.length-1 := by simp [cut]

theorem many_length (f : Binary) (x : List f.K) (t : Nat) :
    ((cut f)^[t] x).length = x.length-t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply',cut_length,ih,Nat.sub_sub]

namespace Known
variable {I : Type} {e : Env I} {f : I → Binary} {x : (i : I) → List (f i).K}

theorem head (v : Known e f x) (w : Width e f) (le : ∀ i, 0 < (x i).length) :
    Value e f (fun i => (x i).headD 0) := by
  refine (v.get w (fun i => ⟨0,le i⟩) (Count.const _ 0)).eq ?_
  intro i
  suffices ∀ (z : List (f i).K) (h : 0 < z.length), z.get ⟨0,h⟩ = z.headD 0 from
    this _ _
  rintro (_|⟨x,xs⟩) pos
  · contradiction
  · rfl

theorem project (v : Known e f x) (field : Ready e f) (le : ∀ i, 0 < (x i).length) :
    Known e f (fun i => cut (f i) (x i)) := by
  have first := v.head field.width le
  have rest := v.tail field.width
  refine make field.width (rest.count.congr (fun _ => by simp [cut])) ?_
  intro J d a j access idx
  have inRange (u : J) : (j u).val < (x (a u)).tail.length := by
    have bound := (j u).isLt
    simpa only [cut,List.length_map] using bound
  have t := (rest.pull access).get (field.pull access).width
    (fun u => ⟨(j u).val,inRange u⟩) idx
  refine ((field.pull access).mul t (t.add (first.pull access))).eq ?_
  intro u
  unfold cut
  erw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_map]
  rfl

theorem many (v : Known e f x) (field : Ready e f) {n : I → Nat}
    (steps : Count e n) (le : ∀ i, n i ≤ (x i).length) :
    Known e f (fun i => (cut (f i))^[n i] (x i)) := by
  refine ⟨(v.count.sub steps).congr (fun _ => by simp [many_length]),?_⟩
  let state := fun i t => symbols (f i) ((cut (f i))^[t] (x i))
  refine steps.iterate state v.data ⟨_,v.count.bound.mul field.width.bound,?_⟩ ?_
  · intro i j _
    simp only [state,length,many_length]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  intro J d a t access idx lt acc
  have cur : Known d (fun j => f (a j)) (fun j => (cut (f (a j)))^[t j] (x (a j))) :=
    ⟨((v.count.pull access).sub idx).congr (fun _ => by simp [many_length]),acc⟩
  have pos (j : J) : 0 < ((cut (f (a j)))^[t j] (x (a j))).length := by
    rw [many_length]
    exact Nat.sub_pos_of_lt ((lt j).trans_le (le (a j)))
  exact (cur.project (field.pull access) pos).data.congr
    fun _ => by simp only [state,Function.iterate_succ_apply']

end Known
end Uxn.ZK.Proof.Domain
