import ZKVM.Proof.Universal.Geometry

/-! The honest polynomial backend. Each constraint group is evaluated
on three translates. Horner composition happens before division, so
even a group with thousands of constraints contributes only two columns. -/
namespace Uxn.ZK.Proof.Universal.Geometry
open Proximity Constraint Uxn.ZK.Proof.Additive Polynomial

variable {c h k s : Nat} {slots : Fin s → Row h}
    (g : Air (grid c slots) (Fin k))

def rawGroup (z : Scalar c h) (v : Fin k → DataAt c h) (a : Fin s) : DataAt c h :=
  fun t =>
    let w := Vector.ofFn fun j => v j t
    let u := subspace c 0 (h+1)
    let den := (u.vanish (t-outside c 0 (h+1)))⁻¹
    Table.build fun i =>
      fold z (g.run a (values u t i) (fun j => w[j.val].get i)
        (fun j => w[j.val].get (Cube.flip (slots a) i))) * den

def solve (z : Scalar c h) (v : Fin k → DataAt c h) (r : Fin s → Cells c h) (a : Fin s) :=
  quotient (subspace c 0 (h+1)) (second c 0 (h+1)) (third c 0 (h+1)) (rawGroup g z v a) (r a)

abbrev Key (k s : Nat) := Air.Column (Fin k) (Fin s)

def assemble (v : Fin k → DataAt c h) (q : Fin s → DataAt c h × DataAt c h) :
    Key k s → DataAt c h
  | .inl j => v j
  | .inr (a,false) => (q a).1
  | .inr (a,true) => (q a).2

variable {v : Fin k → DataAt c h} {p : Fin k → (Scalar c h)[X]}

def RepresentsAll (v : Fin k → DataAt c h) (p : Fin k → (Scalar c h)[X]) :=
  ∀ i, Encodes (subspace c 0 (h+1)) (v i) (p i)

def sourceRows (p : Fin k → (Scalar c h)[X]) : Mat (Fin k) (Row h) (Scalar c h) :=
  fun j i => (p j).eval (values (subspace c 0 (h+1)) (outside c 0 (h+1)) i)

theorem raw_correct (ok : RepresentsAll v p) {z : Scalar c h} {a : Fin s} {Q : (Scalar c h)[X]}
    (identity : ∀ x, fold z (g.run a x (fun j => (p j).eval x)
      (fun j => (p j).eval (x + (grid c slots).offset a))) = (grid c slots).zero x * Q.eval x)
    {t : Scalar c h} (out : Apart (subspace c 0 (h+1)) (outside c 0 (h+1)) t) :
    Represents (subspace c 0 (h+1)) t (rawGroup g z v a t) Q := by
  intro i
  let u := subspace c 0 (h+1)
  have read (l : Row h) : (fun j : Fin k => (Vector.ofFn (fun a => v a t))[j.val].get l) =
      fun j => (p j).eval (values u t l) := by
    funext j
    rw [Vector.getElem_ofFn]
    exact (ok j).2 t l
  have denom : (grid c slots).zero (values u t i) = u.vanish (t-outside c 0 (h+1)) :=
    constant u t _ i
  rw [rawGroup,Table.get_build,read,read,shifted c slots,identity,denom]
  rw [mul_comm _ (Q.eval _),mul_assoc,mul_inv_cancel₀ out,mul_one]

theorem solve_correct (ok : RepresentsAll v p) {z : Scalar c h}
    (valid : g.Combined (sourceRows p) z) (r : Fin s → Cells c h) (a : Fin s) :
    ∃ x y : (Scalar c h)[X],
      Encodes (subspace c 0 (h+1)) (solve g z v r a).1 x ∧
      Encodes (subspace c 0 (h+1)) (solve g z v r a).2 y ∧
      ∀ t, fold z (g.run a t (fun j => (p j).eval t)
        (fun j => (p j).eval (t + (grid c slots).offset a))) =
        (grid c slots).zero t * (x.eval t - (grid c slots).splitter t * y.eval t) := by
  let d := grid c slots
  obtain ⟨Z,mz,dz,hz⟩ := d.vanish
  obtain ⟨B,mb,db,hb⟩ := d.split
  have low (i : Fin k) : (p i).natDegree < 2 * Fintype.card (Row h) := by
    rw [size]
    exact (ok i).1
  obtain ⟨e,deg,ev⟩ := g.compose z a p low
  have div : e = Z * (e /ₘ Z) := by
    apply divisible d.distinct mz dz d.pos (fun i => (hz _).symm.trans (d.roots i))
    intro i
    rw [← ev,← d.onSource]
    exact valid a i
  have id (t) : fold z (g.run a t (fun j => (p j).eval t)
      (fun j => (p j).eval (t + d.offset a))) = d.zero t * (e /ₘ Z).eval t := by
    rw [ev,hz,← eval_mul,← div]
  have bound : (e /ₘ Z).natDegree < 3 * 2^dim 0 (h+1) := by
    rw [natDegree_divByMonic _ mz,dz,← Cube.card_bits]
    change e.natDegree - Fintype.card (Row h) < 3 * Fintype.card (Row h)
    omega
  have split (t) : B.eval t = (subspace c 0 (h+1)).vanish (t-0) := (hb t).symm
  obtain ⟨x,y,hx,hy,identity,_⟩ := quotient_correct (r a) (sepB c 0 (h+1))
    (sepC c 0 (h+1)) (sepBC c 0 (h+1)) mb (db.trans (Cube.card_bits _)) split bound
    (raw_correct g ok id (sepA c 0 (h+1))) (raw_correct g ok id (hidden _ _ _ (unit 0)))
    (raw_correct g ok id (hidden _ _ _ (unit 1)))
  exact ⟨x,y,hx,hy,fun t => by rw [id,identity,eval_sub,eval_mul,← hb]⟩

def encoded (z : Scalar c h) (v : Fin k → DataAt c h) (r : Fin s → Cells c h) :
    Mat (Key k s) (Point h) (Scalar c h) :=
  fun j => expand (assemble v (solve g z v r) j)

theorem encoded_correct (ok : RepresentsAll v p) {z : Scalar c h}
    (valid : g.Combined (sourceRows p) z) (r : Fin s → Cells c h) :
    (∀ j, encoded g z v r j ∈ (grid c slots).code) ∧
    ∀ i a, g.check z (encoded g z v r) i a := by
  choose x y hx hy identity using solve_correct g ok valid r
  constructor
  · rintro (j|⟨a,_|_⟩)
    · exact expand_mem slots (ok j)
    · exact expand_mem slots (hx a)
    · exact expand_mem slots (hy a)
  · intro i a
    let d := grid c slots
    have eq (i) : (fun j => encoded g z v r (.inl j) i) =
        fun j => (p j).eval (d.publicPoint i) := funext fun j => expand_correct slots (ok j) i
    have left : encoded g z v r (.inr (a,false)) i = (x a).eval (d.publicPoint i) :=
      expand_correct slots (hx a) i
    have right : encoded g z v r (.inr (a,true)) i = (y a).eval (d.publicPoint i) :=
      expand_correct slots (hy a) i
    rw [Air.check,eq,eq,d.onGrid,left,right]
    exact identity _ _

def prove (z : Scalar c h) (v : Mat (Fin k) (Row h) (Scalar c h))
    (noise : Fin k → Cells c h) (r : Fin s → Cells c h) :=
  encoded g z (extendAll (fun j => Table.build (v j)) noise) r

theorem complete {t : Mat (Fin k) (Row h) (Scalar c h)} (valid : g.Valid t)
    (z : Scalar c h) (noise : Fin k → Cells c h) (r : Fin s → Cells c h) :
    (∀ j, prove g z t noise r j ∈ (grid c slots).code) ∧
    ∀ i a, g.check z (prove g z t noise r) i a := by
  obtain ⟨p,ok,src,_⟩ := extendAll_correct (fun j => Table.build (t j)) noise
  have eq : t = sourceRows p := by
    funext j i
    simpa only [Table.get_build,sourceRows] using src j i
  exact encoded_correct g ok (g.combine (eq ▸ valid) z) r

end Uxn.ZK.Proof.Universal.Geometry
