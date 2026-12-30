import ZKVM.Proof.Universal.AdjacentAir.ArgumentSlots.Layout

/-! Only requested packets must be equal to the slots used by the host.
The other values are arbitrary field elements subject to the same
permutation. This avoids duplicating all packet bits in this table. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots
open Geometry Proximity Cpu.Air Arguments Polynomial
variable {c h k d : Nat} {x : PublicInput} {rs : Requests}

def Linked (b : Before c h) (d : Nat) (rs : Requests) :=
  rs.length = 2^h ∧ ∀ i p, rs[i.val]? = some (some p) →
    Fits d p ∧ value b i = pack (FieldAt c h) d p

def wire (c h : Nat) (s : PortBits (Fin k) d) (dst : Fin k) :
    Block (Scalar c h) k (budget h) 2 where
  run _ r :=
    [r s.active * (r dst - linear (MemoryAir.basis (FieldAt c h) (width d))
      (r ∘ lanes.symm s))]
  count := 1
  bounded _ _ := Nat.le_refl 1
  degree p low := by
    let basis := MemoryAir.basis (FieldAt c h) (width d)
    let v := linear (C ∘ basis) (p ∘ lanes.symm s)
    have degree : v.natDegree ≤ budget h := natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le ..).trans (low (lanes.symm s i))
    refine ⟨[p s.active * (p dst - v)],?_,?_⟩
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      rw [two_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add (low _) (degree_sub (low _) degree))
    · intro t
      simp [v,linear,basis,eval_finsetSum]

def Reports (r : PortBits (Scalar c h) d) : Option Packet → Prop
  | none => r.active = 0
  | some p => Fits d p ∧ r = port _ d p

theorem wire_iff (s : PortBits (Fin k) d) (dst : Fin k) (r : Lane (Scalar c h) k)
    (a : Option Packet) (t : Scalar c h) (host : Reports (s.map r) a) :
    Vanish ((wire c h s dst).run t r) ↔
      ∀ p, a = some p → Fits d p ∧ r dst = pack (FieldAt c h) d p := by
  simp only [wire,Vanish,List.forall_mem_singleton,← lanes_map]
  cases a with
  | none =>
    have eq : r s.active = 0 := host
    simp [eq]
  | some p =>
    obtain ⟨valid,eq⟩ := host
    have active : r s.active = 1 := congrArg PortBits.active eq
    rw [eq,active,one_mul,sub_eq_zero,linear_pack]
    simp [valid]

theorem linked_iff (s : PortBits (Fin k) d) (dst : Fin k) (m : Matrix c h k)
    (b : Before c h) (copy : ∀ i, read m i dst = value b i)
    (size : rs.length = 2^h)
    (host : ∀ i, Reports (s.map (read m i)) (rs[i.val]?.getD none)) :
    Linked b d rs ↔
    ∀ i, Vanish ((wire c h s dst).run (point c h i) (read m i)) := by
  rw [Linked,and_iff_right size]
  apply forall_congr'
  intro i
  rw [wire_iff _ _ _ _ _ (host i),copy]
  have lt : i.val < rs.length := by rw [size]; exact i.isLt
  simp [List.getElem?_eq_getElem lt]

end Uxn.ZK.Proof.Universal.AdjacentAir.ArgumentSlots
