import ZKVM.Proof.RO.Coins

/-! Batched reads of the bit oracle in request order. -/
namespace Uxn.ZK.Proof.RO.Batch

def ask : List Bits → Read Bits
  | [] => pure []
  | s :: xs => do
    let b ← bit s
    return b :: (← ask xs)

private theorem ask_cons (s : Bits) (xs : List Bits) (h : Oracle) :
    ask (s :: xs) h = ((bit s h).1 :: (ask xs (bit s h).2).1,(ask xs (bit s h).2).2) := rfl

private theorem ask_append (xs ys : List Bits) (h : Oracle) :
    ask (xs ++ ys) h =
      ((ask xs h).1 ++ (ask ys (ask xs h).2).1,(ask ys (ask xs h).2).2) := by
  induction xs generalizing h with
  | nil => rfl
  | cons s xs ih => rw [List.cons_append,ask_cons,ask_cons,ih]; rfl

private theorem ask_length (xs : List Bits) (h : Oracle) : (ask xs h).1.length = xs.length := by
  induction xs generalizing h with
  | nil => rfl
  | cons s xs ih => rw [ask_cons,List.length_cons]; simp only [List.length_cons,ih]

def requests (s : Bits) (off n : Nat) := (List.range n).map fun i => key s (off+i)

end Uxn.ZK.Proof.RO.Batch
