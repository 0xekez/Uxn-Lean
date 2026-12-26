import ZKVM.Proof.Stream.Scan
import ZKVM.Proof.Arithmetic.Blocks

/-! Compose one pass, preserving the order of records and oracle calls. -/
namespace Uxn.ZK.Proof.Stream.Scan
open Compute Compiler

variable {p : Routine Unit} {v : Port} {n : Nat}
  {x y : Fin n → Bits} {t : Fin n → Nat} {s : Nat → Bits} {g : Nat → Oracle}

def fees (s : Nat → Bits) (x y : Fin n → Bits) (t : Fin n → Nat) :=
  (List.ofFn fun i => charge (s i.val) (x i) (y i) (t i)).sum

def cost (s : Nat → Bits) (x y : Fin n → Bits) (t : Fin n → Nat) :=
  initial (s 0)+(fees s x y t+final (s n) (blocks y))

private theorem walk
    (step : ∀ j, Sends v p (pair (s j.val) (x j)) (g j.val)
      (t j) (pair (y j) (s (j.val+1))) (g (j.val+1))) (i w out : Bits) :
    Moves v (Routine.loop (body p) ()) (frame (s 0) ++ (frame (records (List.ofFn x)) ++ i))
      (frame out.reverse ++ w) (g 0) (fees s x y t+final (s n) (out++blocks y)) ()
      (frame (pair (out++blocks y) (s n)) ++ i) w (g n) := by
  induction n generalizing s g out with
  | zero =>
    simp only [fees,blocks,List.ofFn_zero,List.flatten_nil,List.append_nil,List.sum_nil,Nat.zero_add]
    exact Moves.stop (body := body p) (a := ()) (done i w out v (g 0) (s 0))
  | succ n ih =>
    have rest := ih (x := fun j => x j.succ) (y := fun j => y j.succ)
      (t := fun j => t j.succ) (s := fun j => s (j+1)) (g := fun j => g (j+1))
      (fun j => step j.succ) (out ++ y 0)
    simp only [blocks,List.ofFn_succ,List.flatten_cons,records_cons,← List.append_assoc out]
      at rest ⊢
    simp only [fees,List.ofFn_succ,List.sum_cons,Fin.val_zero,Fin.val_succ] at rest ⊢
    rw [Nat.add_assoc]
    exact Moves.again (body := body p) (a := ()) (a' := ())
      (more i w out _ (step 0)) rest

theorem run
    (step : ∀ j, Sends v p (pair (s j.val) (x j)) (g j.val)
      (t j) (pair (y j) (s (j.val+1))) (g (j.val+1))) :
    Sends v (scan p) (pair (s 0) (records (List.ofFn x))) (g 0) (cost s x y t)
      (pair (blocks y) (s n)) (g n) := by
  intro i w
  exact (start i w v (g 0) (s 0) _).seq (walk step i w [])

theorem carries
    (step : ∀ j, p.Carries (frame (pair (s j.val) (x j))) (t j)
      (frame (pair (y j) (s (j.val+1))))) :
    (scan p).Carries (frame (pair (s 0) (records (List.ofFn x)))) (cost s x y t)
      (frame (pair (blocks y) (s n))) :=
  Sends.carries fun v g => run (g := fun _ => g) (fun j => Sends.pure v g (step j))

end Uxn.ZK.Proof.Stream.Scan
