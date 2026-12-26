import ZKVM.Proof.Universal.AdjacentAir.Writes.Fingerprint
import ZKVM.Proof.Universal.Cpu.Row

/-!
The ten event wires carry the two channel flags followed by eight
little-endian value bits. Inactive rows need only clear both flags.
The host supplies these fixed projections before receiving alpha.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Writes
open Proximity Cpu.Air Polynomial
open MemoryAir (basis)
open private partial_sum from ZKVM.Proof.Universal.MemoryAir.Pack

variable {R : Type} {n d : Nat}

def lane (j : Fin 9) : Fin 10 :=
  if low : j.val < 8 then ⟨j.val+2,by omega⟩ else 1

def Typed [Zero R] [One R] (r : Lane R 10) : Option Host.Write → Prop
  | none => r 0 = 0 ∧ r 1 = 0
  | some (.stdout b) => r 0 = 1 ∧ r 1 = 0 ∧
      ∀ i : Fin 8, r ⟨i.val+2,by omega⟩ = bits R b.toBitVec i
  | some (.stderr b) => r 0 = 0 ∧ r 1 = 1 ∧
      ∀ i : Fin 8, r ⟨i.val+2,by omega⟩ = bits R b.toBitVec i

def fromCpu (r : Cpu.Retirement R) : Lane R 10 :=
  Fin.cons r.stdout (Fin.cons r.stderr r.value)

theorem fromCpu_typed (R : Type) [Zero R] [One R] (r : Retire) (w : Option Host.Write)
    (ok : r.writes = w.toList) : Typed (fromCpu (Cpu.Retirement.encode R r)) w := by
  cases w with
  | none => simp [fromCpu,Cpu.Retirement.encode,ok,Typed]
  | some w =>
    cases w <;> simp [fromCpu,Cpu.Retirement.encode,ok,Typed] <;>
      intro i <;> change Fin.cons _ (Fin.cons _ _) i.succ.succ = _ <;>
      rw [Fin.cons_succ,Fin.cons_succ]

theorem Typed.byte [Zero R] [One R] {r : Lane R 10} {w : Host.Write}
    (ok : Typed r (some w)) (i : Fin 9) : r (lane i) = liftBit ((pack w).testBit i.val) := by
  cases w with
  | stdout b =>
    rw [Typed] at ok
    by_cases lo : i.val < 8
    · rw [lane,dif_pos lo,ok.2.2 ⟨i.val,lo⟩]
      rfl
    · rw [lane,dif_neg lo,ok.2.1,pack]
      rw [show i.val = 8 by omega,Nat.testBit_lt_two_pow b.toNat_lt]
      rfl
  | stderr b =>
    rw [Typed] at ok
    rw [pack,show 256 + b.toNat = 2^8*1 + b.toNat by omega,
      Nat.testBit_two_pow_mul_add _ b.toNat_lt]
    by_cases lo : i.val < 8
    · rw [lane,dif_pos lo,ok.2.2 ⟨i.val,lo⟩,if_pos lo]
      rfl
    · rw [lane,dif_neg lo,ok.2.1,if_neg lo,show i.val = 8 by omega]
      rfl

def linear [CommRing R] (b : Lane R 9) (r : Lane R 10) := ∑ i, b i * r (lane i)

theorem Typed.packed (f : Binary) {r : Lane f.K 10} {w : Host.Write}
    (ok : Typed r (some w)) : linear (basis f 9) r = encode f w := by
  simp only [linear,ok.byte,partial_sum,encode]
  apply congrArg f.encode
  funext i
  by_cases lo : i.val < 9
  · have hit : ∃ j ∈ (Finset.univ : Finset (Fin 9)), i.val = j.val :=
      ⟨⟨i.val,lo⟩,Finset.mem_univ _,rfl⟩
    rw [decide_eq_true hit,Bool.true_and]
  · have bound := (pack_lt w).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt lo))
    simp [Nat.testBit_lt_two_pow bound]

def advance [CommRing R] (b : Lane R 9) (alpha : R) (r : Lane R 10) (prev : R) :=
  prev + (r 0 + r 1) * (alpha * prev + linear b r - prev)

def step (f : Binary) (alpha prev : f.K) : Option Host.Write → f.K
  | none => prev
  | some w => push f alpha prev w

theorem Typed.advance_eq (f : Binary) (alpha prev : f.K)
    {r : Lane f.K 10} {w : Option Host.Write} (ok : Typed r w) :
    advance (basis f 9) alpha r prev = step f alpha prev w := by
  cases w with
  | none => simp [advance,step,ok.1,ok.2]
  | some w =>
    have active : r 0 + r 1 = 1 := by
      cases w <;> simp only [Typed] at ok <;> simp [ok.1,ok.2.1]
    rw [advance,active,one_mul,ok.packed,add_sub_cancel,step,push]

theorem degree_advance [CommRing R] (b : Lane R 9) (alpha : R)
    {r : Lane R[X] 10} {p : R[X]} (low : Bounded d r) (small : p.natDegree ≤ d) :
    (advance (C ∘ b) (C alpha) r p).natDegree ≤ d+d := by
  have lin : (linear (C ∘ b) r).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le ..).trans (low _)
  have add {x y : R[X]} {k : Nat} (a : x.natDegree ≤ k) (b : y.natDegree ≤ k) :
      (x+y).natDegree ≤ k := (natDegree_add_le ..).trans (max_le a b)
  exact add (small.trans (Nat.le_add_right ..)) (natDegree_mul_le.trans
    (Nat.add_le_add (add (low _) (low _))
      (degree_sub (add ((natDegree_C_mul_le ..).trans small) lin) small)))

theorem eval_advance [CommRing R] (t : R) (b : Lane R 9) (alpha : R)
    (r : Lane R[X] 10) (p : R[X]) :
    eval t (advance (C ∘ b) (C alpha) r p) =
      advance b alpha (eval t ∘ r) (eval t p) := by
  simp only [advance,linear,eval_finsetSum,eval_add,eval_mul,eval_sub,eval_C,Function.comp_apply]

end Uxn.ZK.Proof.Universal.AdjacentAir.Writes
