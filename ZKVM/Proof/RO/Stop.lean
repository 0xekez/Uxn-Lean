import ZKVM.Proof.RO.Risk

/-! Addition and rescaling of the risk bound. -/
namespace Uxn.ZK.Proof.RO.Risk

variable {Q F G : Nat}

def add (r : Risk Q F) (s : Risk Q G) : Risk Q (F+G) where
  score t := r.score t + s.score t
  empty := by rw [r.empty,s.empty,Nat.zero_add]
  step t len k new := by
    have := r.step t len k new
    have := s.step t len k new
    omega

def scale (r : Risk Q F) (c : Nat) : Risk Q (c*F) where
  score t := c * r.score t
  empty := by rw [r.empty,Nat.mul_zero]
  step t len k new := by
    rw [← Nat.mul_add,← Nat.mul_add,Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (r.step t len k new)

end Uxn.ZK.Proof.RO.Risk
