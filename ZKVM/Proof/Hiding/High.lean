import ZKVM.Proof.Hiding.Response
import ZKVM.Proof.RO.Coins

/-!
The simulator samples a degree < M polynomial for the high
quotient column. On the observed coordinates, the discrepancy
from the unmasked high column fits into another polynomial of
degree < M. Absorb the discrepancy in the simulator's mask.
-/
namespace Uxn.ZK.Proof.Hiding
open Uxn.ZK.Proof.Additive Proximity Columns Constraint Polynomial

abbrev Masks (n b h k : Nat) := Fin k → RowTable n b h

def trace (v r : Masks n b h k) := board (cache (extendAll v r))

def empty (n b h k : Nat) : Masks n b h k := fun _ => Table.build (fun _ => 0)

variable {n b h k l : Nat} {J : Finset (Position b h)}

def read (v : Column n b h) (i : Position b h) :=
  (v (label n b h (select i))).get (localIndex i)

theorem read_cache (v : Fin k → Column n b h) (c : Fin k) (i : Position b h) :
    board (cache v) c i = read (v c) i := by
  rw [board,cache,Vector.getElem_ofFn,Table.get_build,read]

def short (r : RowTable n b h) : Column n b h :=
  fun t => transfer (subspace n b h) (second n b h) t r

theorem high_match (room : J.card ≤ 2^dim b h) (v : Column n b h) :
    ∃ e : Equiv.Perm (RowTable n b h), ∀ r, ∀ i ∈ J,
      read (short (e r)) i =
        read (quotient (subspace n b h) (second n b h) (third n b h) v r).2 i := by
  let u := subspace n b h
  let y := second n b h
  let a : RowTable n b h := Table.build fun _ => 0
  let base := (quotient u y (third n b h) v a).2
  obtain ⟨q,deg,hit⟩ := interpolate_on (domain n b h).inj J (read base)
  have pos := Nat.two_pow_pos (dim b h)
  have dy : u.vanish (y-0) ≠ 0 := sepB n b h
  let scale : Equiv.Perm (RowTable n b h) := change fun _ => (Equiv.mulLeft₀ _ dy).symm
  refine ⟨scale.trans (move u y q),?_⟩
  intro r i mem
  obtain ⟨p,small,val⟩ := represent u y (scale r)
  have diff (j : Address b h) : r.get j = a.get j + u.vanish (y-0) * p.eval (values u y j) := by
    rw [← val,show a.get j = 0 from Table.get_build _ _,zero_add]
    unfold scale
    rw [changed]
    exact ((Equiv.mulLeft₀ _ dy).apply_symm_apply (r.get j)).symm
  have mask : Represents u y (move u y q (scale r)) (p+q) := by
    intro j
    rw [moved,val,eval_add]
  have sum := (natDegree_add_le p q).trans_lt (max_lt small (show q.natDegree < 2^dim b h by omega))
  rw [read,short,Equiv.trans_apply,transfer_correct sum mask,read,
    response (sepB n b h) (sepC n b h) (sepBC n b h) small diff,
    value_eq,eval_add,hit i mem]
  exact add_comm _ (read base i)

def high (r : Masks n b h l) : Board n b h l := board (cache (fun j => short (r j)))

/-- Program only fresh bits. Prior oracle answers take precedence. -/
def program (s : Bits) (d : Bits) : RO.Read Unit := fun g =>
  ((), (d.zipIdx).foldl (fun o p => (o.answer (RO.key s p.2) (some p.1)).2) g)

end Uxn.ZK.Proof.Hiding
