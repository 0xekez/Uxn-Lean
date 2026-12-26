import ZKVM.Proof.Universal.Pinned

/-! The prover stores all sixteen public cosets once. Each of the
three cosets used in quotient generation is read out of this cache.
The proof identifies the cached computation with the polynomial encoder. -/
namespace Uxn.ZK.Proof.Universal.Geometry
open Uxn.ZK.Proof.Additive Proximity Constraint

abbrev Storage (c h k : Nat) := Cache c 0 (h+1) k

variable {c h k s : Nat}

def prepare (v : Mat (Fin k) (Row h) (Scalar c h)) (noise : Fin k → Cells c h) :
    Storage c h k := cache (extendAll (fun j => Table.build (v j)) noise)

def atCosets (a : Storage c h k) (i : Fin k) (t : Scalar c h) : Cells c h :=
  let cells := a[i.val]
  if t = 0 then cells.get (fun _ => false) else
    if t = second c 0 (h+1) then cells.get (unit 0) else cells.get (unit 1)

theorem at_label (v : Fin k → DataAt c h) (i : Fin k) (j : Label)
    (which : j = (fun _ => false) ∨ j = unit 0 ∨ j = unit 1) :
    atCosets (cache v) i (label c 0 (h+1) j) = v i (label c 0 (h+1) j) := by
  simp only [atCosets,cache,Vector.getElem_ofFn,Table.get_build,no_label]
  split
  · next eq => rw [eq]
  · next ne =>
    split
    · next eq => rw [eq]; rfl
    · next other =>
      rcases which with rfl|rfl|rfl
      · exact (ne (no_label ..)).elim
      · exact (other rfl).elim
      · rfl

variable {slots : Fin s → Row h} (g : Air (grid c slots) (Fin k))

theorem solve_cache (z : Scalar c h) (v : Fin k → DataAt c h)
    (r : Fin s → Cells c h) (a : Fin s) :
    solve g z (atCosets (cache v)) r a = solve g z v r a := by
  have one (t : Scalar c h) (same : ∀ i, atCosets (cache v) i t = v i t) :
      rawGroup g z (atCosets (cache v)) a t = rawGroup g z v a t := by
    simp only [rawGroup,same]
  have zero := fun i => at_label v i (fun _ => false) (.inl rfl)
  rw [no_label] at zero
  have first := one _ zero
  have second_ := one (second c 0 (h+1)) (fun i => at_label v i (unit 0) (.inr (.inl rfl)))
  have third_ := one (third c 0 (h+1)) (fun i => at_label v i (unit 1) (.inr (.inr rfl)))
  simp only [solve,quotient,ratio,first,second_,third_]

def materialize (z : Scalar c h) (a : Storage c h k) (r : Fin s → Cells c h) :
    Circuit.Words c h k s :=
  let pieces := Vector.ofFn fun j =>
    let q := solve g z (atCosets a) r j
    (expand q.1,expand q.2)
  fun j => match j with
    | .inl i => board a i
    | .inr (j,false) => pieces[j.val].1
    | .inr (j,true) => pieces[j.val].2

theorem materialize_eq (z : Scalar c h) (t : Mat (Fin k) (Row h) (Scalar c h))
    (noise : Fin k → Cells c h) (r : Fin s → Cells c h) :
    materialize g z (prepare t noise) r = prove g z t noise r := by
  funext j
  rcases j with i|⟨i,_|_⟩
  · funext x
    simp only [materialize,prepare,board,cache,Vector.getElem_ofFn]
    rfl
  · simp only [materialize,prepare,Vector.getElem_ofFn,solve_cache]
    rfl
  · simp only [materialize,prepare,Vector.getElem_ofFn,solve_cache]
    rfl

private theorem get_ofFn {α : Type} {m : Nat} (a : Fin m → α) (i : Fin m) :
    (Vector.ofFn a).get i = a i := by
  change (Vector.ofFn a)[i.val] = _
  rw [Vector.getElem_ofFn]

theorem prepare_join {l : Nat}
    (x : Mat (Fin k) (Row h) (Scalar c h)) (y : Mat (Fin l) (Row h) (Scalar c h))
    (r : Fin k → Cells c h) (t : Fin l → Cells c h) :
    Fin.append (fun i : Fin k => (prepare x r).get i) (fun i : Fin l => (prepare y t).get i) =
      fun i => (prepare (Fin.append x y) (Fin.append r t)).get i := by
  funext i
  cases i using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,prepare,cache,get_ofFn,extendAll]

def together {l : Nat} (x : Storage c h k) (y : Storage c h l) : Storage c h (k+l) :=
  Vector.ofFn (Fin.append x.get y.get)

theorem together_eq {l : Nat}
    (x : Mat (Fin k) (Row h) (Scalar c h)) (y : Mat (Fin l) (Row h) (Scalar c h))
    (r : Fin k → Cells c h) (t : Fin l → Cells c h) :
    together (prepare x r) (prepare y t) =
      prepare (Fin.append x y) (Fin.append r t) := by
  rw [together,prepare_join]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  rfl

theorem materialize_original {l : Nat} (x : Storage c h k) (y : Storage c h l)
    {g : Air (grid c slots) (Fin (k+l))} (z : Scalar c h) (r : Fin s → Cells c h)
    (i : Fin (k+l)) :
    materialize g z (together x y) r (.inl i) = Fin.append (board x) (board y) i := by
  have eq : (together x y).get i = Fin.append x.get y.get i := get_ofFn _ _
  change board (together x y) i = _
  funext p
  change (((together x y).get i).get (select p)).get (localIndex p) = _
  rw [eq]
  cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> rfl

theorem expand_mask (c : Nat) (slots : Fin s → Row h) (a b : Cells c h) :
    expand (Uxn.ZK.Proof.Additive.extend (subspace c 0 (h+1)) (outside c 0 (h+1)) 0 a b) ∈ (grid c slots).code := by
  obtain ⟨p,ok,all⟩ := extension a b (sepA c 0 (h+1))
  exact expand_mem slots (p := p) ⟨ok.1,all⟩

end Uxn.ZK.Proof.Universal.Geometry
