import ZKVM.Proof.Universal.Recover
import ZKVM.Proof.Additive.Store

/-! There are 2^height private nodes and sixteen times as many public
nodes. The FRI terminal degree is zero for every height. The capacity
parameter selects the width of the binary field independently. -/
namespace Uxn.ZK.Proof.Universal.Geometry
open Proximity Constraint Uxn.ZK.Proof.Additive Polynomial

abbrev FieldAt (capacity height : Nat) := field capacity 0 (height+1+1)
abbrev Scalar (capacity height : Nat) := (FieldAt capacity height).K
abbrev Row (height : Nat) := Address 0 (height+1)
abbrev Point (height : Nat) := Position 0 (height+1)
abbrev DataAt (c h : Nat) := Column c 0 (h+1)
abbrev Cells (c h : Nat) := RowTable c 0 (h+1)

variable {c h s : Nat}

def grid (c : Nat) (slots : Fin s → Row h) :
    Domain (Row h) (Point h) (Fin s) (Scalar c h) where
  privatePoint := values (subspace c 0 (h+1)) (outside c 0 (h+1))
  publicPoint := (domain c 0 (h+1)).point
  injective := (domain ..).inj
  distinct := values_inj _ _
  offset a := (subspace c 0 (h+1)).point (slots a)
  source a := Cube.flip (slots a)
  shift a := Cube.flip (Cube.extend _ (slots a))
  pos := by rw [Cube.card_bits]; exact Nat.two_pow_pos _
  size := by
    rw [positions,Cube.card_bits,show dim 0 (h+1) = h by rfl,Nat.pow_succ]
    ring
  onSource := ((subspace c 0 (h+1)).translate (outside c 0 (h+1)) slots).shift
  onGrid a i := (domain c 0 (h+1)).add i (Cube.extend _ (slots a))
  zero x := (subspace c 0 (h+1)).vanish (x - outside c 0 (h+1))
  splitter x := (subspace c 0 (h+1)).vanish (x - 0)
  roots a := by rw [values,add_sub_cancel_right,Cube.vanish_point]
  vanish := by rw [Cube.card_bits]; exact Cube.coset_poly ..
  split := by rw [Cube.card_bits]; exact Cube.coset_poly ..

def layers (c h : Nat) : FriSupport.Layers (Scalar c h) 0 (h+1) :=
  FriSupport.ofCube (domain c 0 (h+1))

theorem public_grid (c : Nat) (slots : Fin s → Row h) :
    (layers c h).points (h+1) = (grid c slots).publicPoint := by
  simp only [layers,FriSupport.ofCube,dif_pos (le_refl _)]
  rw [Cube.atLevel,dif_pos rfl]
  rfl

theorem size (h : Nat) : Fintype.card (Row h) = 2^h := Cube.card_bits _

theorem code (c : Nat) (slots : Fin s → Row h) :
    (grid c slots).code = rs ((layers c h).points (h+1)) (degree 0 (h+1)) := by
  rw [public_grid c slots, Domain.code, size, Proximity.degree,Nat.pow_succ',Nat.pow_zero,Nat.mul_one]

theorem radius (h : Nat) : 4 * Fintype.card (Row h) = FriSupport.quarter 0 (h+1) := by
  rw [size,FriSupport.quarter,Nat.pow_succ]; ring

theorem shifted (c : Nat) (slots : Fin s → Row h) (a : Fin s) (i : Row h) (t : Scalar c h) :
    values (subspace c 0 (h+1)) t (Cube.flip (slots a) i) =
      values (subspace c 0 (h+1)) t i + (grid c slots).offset a :=
  ((subspace c 0 (h+1)).translate t slots).shift a i

def expand (data : DataAt c h) : Point h → Scalar c h :=
  let v := Table.build fun t => data (label c 0 (h+1) t)
  fun i => (v.get (select i)).get (localIndex i)

theorem expand_correct (slots : Fin s → Row h) {v : DataAt c h} {p : (Scalar c h)[X]}
    (ok : Encodes (subspace c 0 (h+1)) v p) :
    ∀ i, expand v i = p.eval ((grid c slots).publicPoint i) := by
  intro i
  simp only [expand,Table.get_build]
  exact (ok.2 _ _).trans (congrArg (fun t => p.eval t) (value_eq c i))

theorem expand_mem (slots : Fin s → Row h) {v : DataAt c h} {p : (Scalar c h)[X]}
    (ok : Encodes (subspace c 0 (h+1)) v p) :
    expand v ∈ (grid c slots).code :=
  ⟨p,by rw [size]; exact Nat.le_sub_one_of_lt ok.1,expand_correct slots ok⟩

end Uxn.ZK.Proof.Universal.Geometry
