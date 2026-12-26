import ZKVM.Proof.Universal.Privacy.Rows

/-!
A random blinder spans the entire scalar code. At fixed weights the sum
of the committed columns is also a codeword, so translating both halves
of the blinder by this codeword preserves the entire mixed word. At the
opened positions the blinder is determined by subtraction.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Constraint Uxn.ZK.Proof.Additive

abbrev Blind (c h : Nat) := Cells c h × Cells c h
abbrev Masks (c h k s : Nat) := RowMasks c h k s × Blind c h
abbrev Weights (c h k s : Nat) := Key k s → Scalar c h

variable {c h k s : Nat} {slots : Fin s → Row h} {J : Finset (Point h)}

def blind (b : Blind c h) :=
  Geometry.expand (Uxn.ZK.Proof.Additive.extend (subspace c 0 (h+1))
    (outside c 0 (h+1)) 0 b.1 b.2)

theorem absorb (x : Matrix c h k s) (ok : ∀ j, x j ∈ (grid c slots).code)
    (w : Weights c h k s) :
    ∃ e : Equiv.Perm (Blind c h), ∀ b, blind (e b) = Interleave.mix (blind b) x w := by
  obtain ⟨q,deg,eq⟩ := Interleave.mix_mem (grid c slots).code.zero_mem ok w
  rw [Geometry.size] at deg
  have pos := Nat.two_pow_pos h
  have small : q.natDegree < 2*2^h := by omega
  let u := subspace c 0 (h+1)
  refine ⟨Equiv.prodCongr (Hiding.move u (outside c 0 (h+1)) q) (Hiding.move u 0 q),?_⟩
  intro b
  funext i
  have value : q.eval ((domain c 0 (h+1)).point i) = ∑ j, w j * x j i := by
    exact (eq i).symm.trans (zero_add _)
  simp only [blind,Geometry.expand,Table.get_build,Equiv.prodCongr_apply,Prod.map,u]
  rw [Hiding.shift (sepA c 0 (h+1)) small,value_eq,value]
  rfl

structure View (c h k s : Nat) where
  columns : Matrix c h k s
  mask : Point h → Scalar c h
  top : Point h → Scalar c h

structure Same (slots : Fin s → Row h) (J : Finset (Point h)) (x y : View c h k s) : Prop where
  columns : Match slots J x.columns y.columns
  mask : ∀ i ∈ J, x.mask i = y.mask i
  top : x.top = y.top

namespace Same
variable {x y : View c h k s}

theorem symm (hx : Same slots J x y) : Same slots J y x :=
  ⟨⟨fun j i hi => (hx.columns.1 j i hi).symm,
    fun j i hi => (hx.columns.2 j i hi).symm⟩,fun i hi => (hx.mask i hi).symm,hx.top.symm⟩

end Same

variable (g : Air (grid c slots) (Fin k))
    (z : Scalar c h) (w : Weights c h k s)

def honest (t : Secret c h k) (r : Masks c h k s) : View c h k s :=
  let x := realRows g z t r.1
  let m := blind r.2
  ⟨x,m,Interleave.mix m x w⟩

/-- Executable simulation at fixed challenges, with no private rows. -/
def simulate (r : Masks c h k s) : View c h k s :=
  let x := simulateRows g z r.1
  let v := blind r.2
  ⟨x,fun i => v i - ∑ j, w j * x j i,v⟩

end Uxn.ZK.Proof.Universal.Privacy
