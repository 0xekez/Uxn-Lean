import ZKVM.Proof.Universal.MemoryAir.Packet

/-!
In binary fields, packing is a *linear* map into the field, with one
public basis coefficient per bit. This is the same representation used
by the permutation theorem, including the order of both data bytes.
-/
namespace Uxn.ZK.Proof.Universal.MemoryAir
open Proximity Cpu.Air Polynomial
variable {R S : Type} {h d n : Nat}

def Packet.lane (p : Packet R h) (i : Fin (33+h)) : R :=
  if b : i.val < 8 then p.new ⟨i.val,b⟩
  else if c : i.val < 16 then p.old ⟨i.val-8,by omega⟩
  else if a : i.val < 33 then p.addr ⟨i.val-16,by omega⟩
  else p.time ⟨i.val-33,by omega⟩

theorem Packet.lane_map (f : R → S) (p : Packet R h) (i : Fin (33+h)) :
    (p.map f).lane i = f (p.lane i) := by
  unfold lane map
  split_ifs <;> rfl

theorem Packet.lane_small [CommRing R] {p : Packet R[X] h} (small : p.Small d) :
    Bounded d p.lane := by
  intro i
  unfold lane
  split_ifs
  · exact small.2.2.1 _
  · exact small.2.1 _
  · exact small.1 _
  · exact small.2.2.2 _

theorem Packet.lane_honest (R : Type) [Zero R] [One R] (h : Nat) (e : Entry) (i : Fin (33+h)) :
    (honest R h e).lane i = liftBit ((MemoryPackets.pack e).testBit i.val) := by
  have packed : MemoryPackets.pack e =
      2^8 * (2^8 * (2^17 * e.2 + e.1.addr.code) + e.1.old.toNat) + e.1.new.toNat := by
    unfold MemoryPackets.pack
    omega
  have addrLt : e.1.addr.code < 2^17 := (code_bound _).trans (by decide)
  rw [packed,Nat.testBit_two_pow_mul_add _ e.1.new.isLt,
    Nat.testBit_two_pow_mul_add _ e.1.old.isLt,Nat.testBit_two_pow_mul_add _ addrLt]
  simp only [lane,honest,bits,MemoryAir.addr,BitVec.getLsbD_ofNat]
  split_ifs <;> first | rfl | omega | skip
  · simp only [decide_eq_true (show i.val-16 < 17 by omega),Bool.true_and,
      show i.val-8-8 = i.val-16 by omega]
  · simp only [decide_eq_true (show i.val-33 < h by omega),Bool.true_and,
      show i.val-8-8-17 = i.val-33 by omega]

def basis (f : Binary) (n : Nat) : Lane f.K n :=
  fun i => f.encode (fun j => decide (j.val = i.val))

def linear [CommRing R] (b : Lane R (33+h)) (p : Packet R h) : R :=
  ∑ i, b i * p.lane i

private theorem zero_bits (f : Binary) : f.encode (fun _ => false) = 0 := by
  have zero := f.additive (fun _ => false) (fun _ => false)
  have h : xorBits (m := f.width) (fun _ => false) (fun _ => false) = fun _ => false := by
    funext i
    simp [xorBits]
  rw [h] at zero
  exact add_left_cancel (zero.symm.trans (add_zero _).symm)

private theorem partial_sum (f : Binary) (n x : Nat) (s : Finset (Fin n)) :
    (∑ i ∈ s, basis f n i * liftBit (x.testBit i.val)) =
      f.encode (fun j => decide (∃ i ∈ s, j.val = i.val) && x.testBit j.val) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_bits]
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs,ih]
    have one : basis f n i * liftBit (x.testBit i.val) =
        f.encode (fun j => decide (j.val = i.val) && x.testBit j.val) := by
      cases hx : x.testBit i.val
      · rw [show liftBit false = (0 : f.K) from rfl,mul_zero,← zero_bits f]
        apply congrArg f.encode
        funext j
        by_cases eq : j.val = i.val <;> simp [eq,hx]
      · rw [show liftBit true = (1 : f.K) from rfl,mul_one]
        apply congrArg f.encode
        funext j
        by_cases eq : j.val = i.val <;> simp [eq,hx]
    rw [one,← f.additive]
    apply congrArg f.encode
    funext j
    by_cases eq : j.val = i.val
    · have absent : ¬ ∃ k ∈ s, i.val = k.val :=
        fun ⟨k,hk,same⟩ => hs ((Fin.ext same : i = k).symm ▸ hk)
      simp [xorBits,eq,absent]
    · simp [xorBits,eq]

theorem linear_correct (f : Binary) (e : Entry) (bound : e.2 < 2^h) :
    linear (basis f (33+h)) (Packet.honest f.K h e) = MemoryPackets.encode f e := by
  simp only [linear,Packet.lane_honest,partial_sum,MemoryPackets.encode]
  apply congrArg f.encode
  funext j
  by_cases inside : j.val < 33+h
  · have hit : ∃ i ∈ (Finset.univ : Finset (Fin (33+h))), j.val = i.val :=
      ⟨⟨j.val,inside⟩,Finset.mem_univ _,rfl⟩
    rw [decide_eq_true hit,Bool.true_and]
  · have limit := ((MemoryPackets.pack_lt_iff e h).mpr bound).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt inside))
    simp [Nat.testBit_lt_two_pow limit]

theorem linear_degree [CommRing R] (b : Lane R (33+h)) {p : Packet R[X] h}
    (hp : p.Small d) : (linear (C ∘ b) p).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le ..).trans (Packet.lane_small hp i)

theorem eval_linear [CommRing R] (t : R) (b : Lane R (33+h)) (p : Packet R[X] h) :
    eval t (linear (C ∘ b) p) = linear b (p.map (eval t)) := by
  simp only [linear,eval_finsetSum,eval_mul,Function.comp_apply,eval_C,Packet.lane_map]

end Uxn.ZK.Proof.Universal.MemoryAir
