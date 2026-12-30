import ZKVM.Transparent.Window
import ZKVM.Proof.Segmented.Rows

/-! Pack large FRI words into independent pages. A page can be discarded
after its packed representation has been written. Reader indices use
the same little-endian ordering as the array cache. -/
namespace Uxn.ZK.Transparent.Cube
open Proof.Segmented.Gates (distribute distribute_eq)
variable {w m n t : Nat}

private def address (eq : n*m = t) (i : Fin n) (j : Fin m) : Fin t :=
  ⟨i.val*m+j.val, by
    rw [← eq]
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right m i.isLt)⟩

structure PageTable (w t : Nat) where
  span : Nat
  count : Nat
  positive : 0 < span
  covers : count*span = t
  blocks : Vector (Window.Block w span) count

def PageTable.get (table : PageTable w t) (i : Fin t) : BitVec w :=
  table.blocks[i.val/table.span]'(by
    rw [Nat.div_lt_iff_lt_mul table.positive, table.covers]
    exact i.isLt) |>.get ⟨i.val%table.span,Nat.mod_lt _ table.positive⟩

@[noinline] def pages (m n : Nat) (pos : 0 < m) (eq : n*m = t)
    (f : Fin t → BitVec w) : PageTable w t :=
  let blocks := distribute 3 fun i : Fin n =>
    Window.save true (Vector.ofFn fun j : Fin m => f (address eq i j))
  ⟨m,n,pos,eq,blocks⟩

theorem pages_eq (m n : Nat) (pos : 0 < m) (eq : n*m = t)
    (f : Fin t → BitVec w) (i : Fin t) :
    (pages m n pos eq f).get i = f i := by
  simp only [PageTable.get,pages,distribute_eq,Vector.getElem_ofFn,Window.load]
  apply congrArg f
  apply Fin.ext
  exact Nat.div_add_mod' _ _

@[noinline] def pack {d : Nat} (f : Fin (2^d) → BitVec w) :=
  pages (2^min 15 d) (2^(d-min 15 d)) (by positivity)
    (by rw [← pow_add,Nat.sub_add_cancel (min_le_right ..)]) f

theorem pack_eq {d : Nat} (f : Fin (2^d) → BitVec w) (i : Fin (2^d)) :
    (pack f).get i = f i := pages_eq ..

end Uxn.ZK.Transparent.Cube
