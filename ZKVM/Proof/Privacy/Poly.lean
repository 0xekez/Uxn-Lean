import ZKVM.Proof.Privacy.Watch

/-!
A polynomial in n on the outputs of one fixed chooser. The unary
step budget is available here, unlike in the forgery game.
-/
namespace Uxn.ZK.Proof.Privacy
open Code Logic.Processor

abbrev CostFn := Nat → Run → ByteArray → Nat

def Poly (a : Cost.PPT) (f : CostFn) :=
  ∃ d : Nat, ∀ n ≥ 2, ∀ run saved,
    (bits (run,saved)).length ≤ Protocol.limit a n → f n run saved ≤ n^d

theorem nat_length (n : Nat) : (bits n).length = n+1 := by
  change (List.replicate n true ++ [false]).length = _
  rw [List.length_append,List.length_replicate]
  rfl

theorem run_length (r : Run) (s : ByteArray) :
    (bits (r,s)).length = (bits r.input).length +
      ((bits r.stdin).length + (r.input.steps + 1 + (bits r.output).length)) +
      (bits s).length := by
  change (bits r.input ++ (bits r.stdin ++ (bits r.input.steps ++ bits r.output)) ++
    bits s).length = _
  simp only [List.length_append,nat_length]

namespace Poly
variable {a : Cost.PPT} {f g : CostFn}

theorem mono (p : Poly a f) (le : ∀ n r s, g n r s ≤ f n r s) : Poly a g := by
  obtain ⟨d,h⟩ := p
  exact ⟨d,fun n hn r s ok => (le n r s).trans (h n hn r s ok)⟩

theorem const (c : Nat) : Poly a (fun _ _ _ => c) :=
  ⟨c,fun _ hn _ _ _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)⟩

theorem security : Poly a (fun n _ _ => n) := ⟨1,by simp⟩

theorem add (p : Poly a f) (q : Poly a g) : Poly a (fun n r s => f n r s + g n r s) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := q
  refine ⟨max d e + 1,fun n hn r s ok => ?_⟩
  rw [Nat.pow_succ']
  refine le_trans ?_ (Nat.mul_le_mul_right _ hn)
  rw [two_mul]
  exact Nat.add_le_add ((h n hn r s ok).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    ((k n hn r s ok).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem mul (p : Poly a f) (q : Poly a g) : Poly a (fun n r s => f n r s * g n r s) := by
  obtain ⟨d,h⟩ := p
  obtain ⟨e,k⟩ := q
  refine ⟨d+e,fun n hn r s ok => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (h n hn r s ok) (k n hn r s ok)

theorem pow (p : Poly a f) (d : Nat) : Poly a (fun n r s => f n r s ^ d) := by
  obtain ⟨e,h⟩ := p
  exact ⟨e*d,fun n hn r s ok => by rw [pow_mul]; exact Nat.pow_le_pow_left (h n hn r s ok) _⟩

theorem unary : Poly a (fun n _ _ => (bits n).length) :=
  (security.add (const 1)).mono fun n _ _ => (nat_length n).le

theorem ticks : Poly a (fun n _ _ => Protocol.ticks a n) := (unary.add (const 2)).pow _

theorem chosen : Poly a (fun _ r s => (bits (r,s)).length) := by
  obtain ⟨d,h⟩ := (unary.add (ticks (a := a)))
  exact ⟨d,fun n hn r s ok => ok.trans (h n hn r s ok)⟩

theorem steps : Poly a (fun _ r _ => r.input.steps) :=
  chosen.mono (by intros; rw [run_length]; omega)

theorem base : Poly a (fun n r _ => size n r.input) := by
  have logs : Poly a (fun _ r _ => r.input.logSteps) :=
    steps.mono (fun _ _ _ => Nat.lt_two_pow_self.le)
  exact (security.add logs).add (const 2)

theorem lift {p : Size.Quantity} (h : Size.Poly p) :
    Poly a (fun n r _ => p n r.input r.output) := by
  obtain ⟨d,le⟩ := h
  exact (base.pow d).mono (fun n r _ => le n r.input r.output)

theorem header (a : Cost.PPT) : Poly a (fun n r s => (Privacy.header n r s).length) := by
  refine (unary.add chosen).mono ?_
  intro n r s
  change (bits n ++ (bits r.input ++ bits s) ++ bits r.output).length ≤ _
  simp only [List.length_append,run_length]
  omega

end Poly
end Uxn.ZK.Proof.Privacy
