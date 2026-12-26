import ZKVM.Proof.Proximity.Domain

/-! Size the binary field for scalar challenges and the initial folding domain. -/
namespace Uxn.ZK.Proof.Proximity

def foldExtra (b : Nat) := b+1

def required (n b h : Nat) := max (n+(2*n+foldExtra b)) (h+(b+3)+1)

def field (n b h : Nat) := Binary.fitting (required n b h)

theorem capacity (n b h : Nat) :
    required n b h ≤ (field n b h).width ∧ (field n b h).width ≤ 2*required n b h :=
  ⟨Binary.fits _,Binary.upper (by unfold required; omega)⟩

theorem spare (n b h : Nat) : h+(b+3) < (field n b h).width :=
  (le_max_right ..).trans (capacity n b h).1

def initial (n b h : Nat) : Cube (field n b h) (h+(b+3)) :=
  Cube.initial (spare n b h).le

def scale (h : Nat) := (h-1).log2+1

theorem scale_covers (h : Nat) : h ≤ 2^scale h := by
  have := Nat.lt_log2_self (n := h-1)
  unfold scale
  omega

theorem scale_le (h : Nat) : 2^scale h ≤ 2*(h+1) := by
  rw [scale,Nat.pow_succ']
  apply Nat.mul_le_mul_left
  by_cases eq : h-1 = 0
  · rw [eq]; simp
  · exact (Nat.log2_self_le eq).trans (by omega)

end Uxn.ZK.Proof.Proximity
