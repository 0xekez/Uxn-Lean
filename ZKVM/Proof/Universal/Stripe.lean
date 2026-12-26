import ZKVM.Proof.Universal.Coset

/-! Parallel tabulation in three contiguous ranges. The caller fills
the first range while two pool tasks fill the others. Join only at the
two range boundaries, preserving the order of the sequential table. -/
namespace Uxn.ZK.Proof.Universal.Stripe
variable {α : Type} {k : Nat}

@[noinline, nospecialize] private def segment (f : Fin k → α) (start len : Nat)
    (fit : start + len ≤ k) : Vector α len :=
  Vector.ofFn fun i => f ⟨start+i.val, by omega⟩

private def three (f : Fin k → α) (a b c : Nat) (size : a+b+c = k) : Vector α k :=
  let middle := Task.spawn fun _ => segment f a b (by omega)
  let last := Task.spawn fun _ => segment f (a+b) c (by omega)
  let first := segment f 0 a (by omega)
  (first ++ middle.get ++ last.get).cast size

private theorem three_eq (f : Fin k → α) (a b c : Nat) (size : a+b+c = k) :
    three f a b c size = Vector.ofFn f := by
  apply Vector.ext
  intro i hi
  simp only [three,Task.spawn,segment,Vector.getElem_cast,Vector.getElem_append,Vector.getElem_ofFn]
  split
  · split <;> apply congrArg f <;> apply Fin.ext <;> dsimp <;> omega
  · apply congrArg f
    apply Fin.ext
    dsimp
    omega

def generate (f : Fin k → α) : Vector α k :=
  if k < 3 then Vector.ofFn f
  else three f (k/3) ((k+1)/3) ((k+2)/3) (by omega)

theorem generate_eq (f : Fin k → α) : generate f = Vector.ofFn f := by
  unfold generate
  split
  · rfl
  · exact three_eq ..

end Uxn.ZK.Proof.Universal.Stripe
