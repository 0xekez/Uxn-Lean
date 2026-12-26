import ZKVM.Proof.Proximity.Packed

/-! Pack the coordinates of a field element directly. The index in the
input closure is unchanged, and the result has the original little-endian
bit ordering. -/
namespace Uxn.ZK.Proof.Proximity.Binary.Packed

variable {w : Nat}

private def gather (x : VectorBits w) : (n : Nat) → n ≤ w → Nat
  | 0, _ => 0
  | n+1, h =>
    let y := gather x n (Nat.le_of_succ_le h)
    if x ⟨n,h⟩ then y ||| (1 <<< n) else y

private theorem gather_bit (x : VectorBits w) (i : Fin w) (n : Nat) (h : n ≤ w) :
    (gather x n h).testBit i.val = (decide (i.val < n) && x i) := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    rw [gather,Nat.shiftLeft_eq,one_mul]
    by_cases eq : n = i.val
    · subst n
      cases e : x i <;> simp [e,ih]
    · have e : i.val < n+1 ↔ i.val < n := by omega
      split <;> simp only [Nat.testBit_or,Nat.testBit_two_pow,ih,eq,e,decide_false,Bool.or_false]

private def direct (x : VectorBits w) := BitVec.ofNat w (gather x w le_rfl)

private theorem direct_eq (x : VectorBits w) : direct x = bits w x := by
  apply (bits w).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  change (direct x).getLsbD i.val = x i
  rw [direct,BitVec.getLsbD_ofNat,gather_bit x i]
  simp [i.isLt]

private def fastBits (w : Nat) : VectorBits w ≃ BitVec w where
  toFun := direct
  invFun := (bits w).symm
  left_inv x := by rw [direct_eq,Equiv.symm_apply_apply]
  right_inv x := by rw [direct_eq,Equiv.apply_symm_apply]

private theorem fastBits_eq (w : Nat) : fastBits w = bits w := by
  apply Equiv.ext
  intro x
  exact direct_eq x

private def fastBinary {f : Binary} {a : Ops f.width} (ok : Correct f a) : Binary where
  K := BitVec f.width
  field := field ok
  eq := inferInstance
  width := f.width
  encode := fastBits _
  additive x y := by
    rw [fastBits_eq]
    exact (binary ok).additive x y
  delta := (decode f).symm f.delta
  nonroot := (binary ok).nonroot

@[csimp] theorem binary_fast : @binary = @fastBinary := by
  funext f a ok
  simp only [binary,fastBinary,fastBits_eq]

end Uxn.ZK.Proof.Proximity.Binary.Packed
