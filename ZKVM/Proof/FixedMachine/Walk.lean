import ZKVM.Proof.FixedMachine.Codes

/-! A pass over framed records with a state change and a
variable-length output at each record. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I A B S : Type}

def walk (f : S → A → S × List B) (s : S) : List A → S × List B
  | [] => (s,[])
  | a::xs =>
    let v := f s a
    let u := walk f v.1 xs
    (u.1,v.2 ++ u.2)

namespace walk
variable (f : S → A → S × List B) (s : S) (xs : List A)

theorem append (ys : List A) :
    walk f s (xs ++ ys) =
      ((walk f (walk f s xs).1 ys).1,(walk f s xs).2 ++ (walk f (walk f s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => simp [walk]
  | cons x xs ih => simp [walk,ih,List.append_assoc]

def state (j : Nat) := (walk f s (xs.take j)).1

theorem next (j : Fin xs.length) :
    state f s xs (j.val+1) = (f (state f s xs j.val) (xs.get j)).1 := by
  rw [state,List.take_add_one,List.getElem?_eq_getElem j.isLt,append]
  rfl

def emit (g : B → Bits) (j : Fin xs.length) :=
  (f (state f s xs j.val) (xs.get j)).2.flatMap g

theorem joined (g : B → Bits) :
    blocks (emit f s xs g) = (walk f s xs).2.flatMap g := by
  induction xs generalizing s with
  | nil => simp [blocks,walk]
  | cons x xs ih =>
    rw [blocks,List.ofFn_succ,List.flatten_cons,walk,List.flatMap_append]
    exact congrArg ((f s x).2.flatMap g ++ ·) (ih (f s x).1)

end walk

variable {e : Source I} {s : I → S} {xs : I → List A}

theorem walking (r : Register S) (t : Register A)
    (f : S → A → S × List B) (g : B → Bits)
    (start : Produces e (fun i => r.put (s i)))
    (data : Produces e (fun i => pack (xs i) t.put)) :
    Produces e (fun i => pair ((walk f (s i) (xs i)).2.flatMap g)
      (r.put (walk f (s i) (xs i)).1)) := by
  let row := fun i j => t.put ((xs i).get j)
  let prev := fun i j => walk.state f (s i) (xs i) j
  let val := fun i j => r.put (prev i j)
  let out := fun i => walk.emit f (s i) (xs i) g
  have input : Produces e (fun i => records (List.ofFn (row i))) := by
    refine data.congr fun i => ?_
    rw [show row i = t.put ∘ (xs i).get from rfl,← List.map_ofFn,List.ofFn_get]
    simp only [pack,records,List.flatMap_map]
  have step : Produces e (fun i => pair (blocks (out i)) (val i (xs i).length)) := by
    refine Produces.scan (s := val) start input data.rows
      ⟨_,Poly.const r.width,fun _ _ _ => r.short _⟩
      ((Poly.const t.width).mono fun _ => t.short _) ?_
    intro J z a j _ p v
    have left := Fixed.get (x := fun k => prev (a k) (j k).val) r p
    have right := Fixed.get (x := fun k => (xs (a k)).get (j k)) t v
    have both := (left.pair right).map (fun z => f z.1 z.2)
    refine (both.compute (fun z => pair (z.2.flatMap g) (r.put z.1))).congr fun k => ?_
    simp only [val,prev,walk.next,out,walk.emit]
  exact step.congr (fun i => by simp [out,walk.joined,val,prev,walk.state])

end Uxn.ZK.Proof.Stream
