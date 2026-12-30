import ZKVM.Proof.Universal.Adjacent

/-! A carry out of i low bits occurs when those i bits are one and
the next bit is zero. Their indicator polynomials have degree below
the row count. Consequently the same difference identity holds on
each shifted coset. One pass through the projection plan gives every
carry selector, even at arbitrary off-domain points. -/
namespace Uxn.ZK.Transparent.Carry
open Proof.Proximity Proof.Universal Proof.Universal.Adjacent Proof.Universal.Geometry
open Polynomial
open private Adjacent.reversed PrefixPlan.compile PrefixPlan.drop_eq from ZKVM.Proof.Universal.Adjacent.Select

variable {h : Nat}

private theorem points (c : Nat) (i : Fin h) (a : Row h) :
    let t := (grid c (slots h)).privatePoint a
    selector c h i.val (fun _ => true) t - selector c h (i.val+1) (fun _ => true) t =
      carry c i t := by
  have hi : Match (i.val+1) (fun _ => true) a ↔
      Match i.val (fun _ => true) a ∧ a i = true := by
    constructor
    · exact fun w => ⟨fun j hj => w j (by omega),w i (by omega)⟩
    · rintro ⟨u,v⟩ j hj
      by_cases ab : j.val < i.val
      · exact u j ab
      · exact (congrArg a (Fin.ext (by omega : j.val = i.val))).trans v
  have lo : Match (i.val+1) (slots h i.castSucc) a ↔
      Match i.val (fun _ => true) a ∧ a i = false := by
    constructor
    · intro w
      refine ⟨fun j hj => (w j (by omega)).trans (decide_eq_true hj),?_⟩
      simpa only [slots,Fin.val_castSucc,lt_self_iff_false,decide_false] using w i (by omega)
    · rintro ⟨u,v⟩ j hj
      by_cases ab : j.val < i.val
      · exact (u j ab).trans (decide_eq_true ab).symm
      · exact (congrArg a (Fin.ext (by omega : j.val = i.val))).trans
          (v.trans (decide_eq_false ab).symm)
  simp only [carry,selector_point,lo,hi]
  by_cases ok : Match i.val (fun _ => true) a <;> cases a i <;> simp [ok]

theorem difference (c : Nat) (i : Fin h) (t : Scalar c h) :
    selector c h i.val (fun _ => true) t - selector c h (i.val+1) (fun _ => true) t =
      carry c i t := by
  obtain ⟨p,hp,ep⟩ := selector_poly c h i.val (fun _ => true)
  obtain ⟨q,hq,eq⟩ := selector_poly c h (i.val+1) (fun _ => true)
  obtain ⟨r,hr,er⟩ := carry_poly c i
  have same : p-q = r := by
    refine Proof.Constraint.unique (grid c (slots h)).distinct
      ((natDegree_sub_le ..).trans_lt ((max_lt hp hq).trans_eq (size h).symm))
      (hr.trans_eq (size h).symm) ?_
    intro a
    rw [eval_sub,← ep,← eq,← er]
    exact points c i a
  rw [ep,eq,er,← eval_sub,same]

private def walk {K : Type} [Field K] : PrefixPlan K → K → K × Array K
  | .done, _ => (1,#[])
  | .layer _ d inv rest, x =>
    let (prev,ys) := walk rest (x*(x+d))
    let cur := (1-x*inv)*prev
    (cur,ys.push (prev-cur))

variable {f : Binary}

private theorem walk_eq (s : Cube f h) (limit : Nat) (x : f.K) :
    let p := PrefixPlan.compile limit s
    let a := walk p x
    (∀ k, h ≤ k → p.run k x = a.1) ∧ a.2.size = h ∧
      ∀ i : Fin h, a.2[i.val]?.getD 0 = p.run i.val x - p.run (i.val+1) x := by
  induction h generalizing x with
  | zero => exact ⟨fun _ _ => rfl,rfl,fun i => Fin.elim0 i⟩
  | succ h ih =>
    obtain ⟨full,sz,diff⟩ := ih s.drop (x*(x+s.delta))
    simp only [PrefixPlan.compile,PrefixPlan.drop_eq,walk]
    refine ⟨?_,by rw [Array.size_push,sz],?_⟩
    · intro k hk
      rw [PrefixPlan.run,if_pos (by omega),full k (by omega)]
    intro i
    by_cases lt : i.val < h
    · rw [Array.getElem?_push,sz,if_neg (by omega)]
      simp only [PrefixPlan.run,if_neg (show ¬ h < i.val by omega),if_neg (show ¬ h < i.val+1 by omega)]
      exact diff ⟨i.val,lt⟩
    · rw [Array.getElem?_push,sz,show i.val = h by omega,if_pos rfl]
      simp only [PrefixPlan.run,if_neg (lt_irrefl h),if_pos (Nat.lt_succ_self h),
        full h le_rfl,full (h+1) (by omega),Option.getD_some]

variable (c h : Nat)

@[noinline] def table :=
  let space := Proof.Constraint.subspace c 0 (h+1)
  let p := PrefixPlan.prepare space h
  let endpt := space.point (fun _ => true) + Proof.Constraint.outside c 0 (h+1)
  (fun (x : Scalar c h) => (walk p (x-endpt)).2, ())

theorem get (x : Scalar c h) (i : Fin h) :
    ((table c h).1 x)[i.val]?.getD 0 = carry c i x := by
  let s := Proof.Constraint.subspace c 0 (h+1)
  have eq := (walk_eq (Adjacent.reversed s) h
    (x-(s.point (fun _ => true) + Proof.Constraint.outside c 0 (h+1)))).2.2 i
  rw [← difference,selector,selector,← PrefixPlan.run_eq _ _ h _ (by omega),
    ← PrefixPlan.run_eq _ _ h _ (by omega)]
  exact eq

end Uxn.ZK.Transparent.Carry
