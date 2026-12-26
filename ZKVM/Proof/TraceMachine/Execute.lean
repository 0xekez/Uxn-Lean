import ZKVM.Proof.TraceMachine.Loop

/-! Run the trace loop over the private stream, restore the IO order
and charge only for the number of ticks and the input length. -/
namespace Uxn.ZK.Proof.Tracing
open Compiler Compiler.Routine Compute Logic Uxn.ZK.Proof.Stream
open Uxn.ZK.Proof.Global (Linked record)
open private finite from ZKVM.Proof.TraceMachine.Loop

local instance : Finite Global.State := finite Codec.state

def tape (t : Nat) (q : Global.State) (xs : Stdin) :=
  pair (unary t) (Register.state.put q ++ input xs)

namespace Writer
variable (f : Writer)

def beginTrace := (separate.seq (save.onStacks swapAux)).seq ((put false).onStacks swapWork)

def exec := (beginTrace.seq
  ((restore Codec.state).bind fun q => loop f.body q)).seq recover

theorem data_size (t : Nat) (q : Global.State) (xs : Stdin) (r : Global.State) :
    (f.data (record t q xs) r).length ≤ f.width*t+f.width := by
  induction t generalizing q xs with
  | zero => simpa [data,record] using f.stop r
  | succ t ih =>
    let row := Global.Row.ofInput q xs
    have h := ih row.move.next (Global.suffix row.move xs)
    rw [show f.data (record (t+1) q xs) r = f.row row ++
      f.data (record t row.move.next (Global.suffix row.move xs)) r by
        rw [record,data,List.flatMap_cons,List.append_assoc]; rfl,List.length_append,Nat.mul_succ]
    have := f.small row
    omega

def cost (t m : Nat) := 10*t+8+(8*t+8)+1+
  (2*Register.state.width+1+f.clock t m)+(4*(f.width*t+f.width)+4)

private theorem placed (i k w start : Bits) (t : Nat) :
    beginTrace.Acts ⟨frame (pair (unary t) start) ++ i,k,w⟩ (10*t+8+(8*t+8)+1) ()
      ⟨frame start ++ i,frame (unary t) ++ k,frame [] ++ w⟩ := by
  have a := separate_pair i k w (unary t) start
  have b := (saved (frame start ++ i) w k (unary t)).onStacks swapAux
  rw [unary_length] at a b
  have c := (put_bit w (frame (unary t) ++ k) (frame start ++ i) false).onStacks swapWork
  exact (a.seq b).seq c

theorem carries (t : Nat) (q : Global.State) (xs : Stdin) (r : Global.State)
    (h : Linked q (record t q xs) r) :
    ∃ n ≤ f.cost t (input xs).length,
      f.exec.Carries (frame (tape t q xs)) n (frame (f.data (record t q xs) r)) := by
  let y := f.data (record t q xs) r
  let start := Register.state.put q ++ input xs
  obtain ⟨n,le,test⟩ := f.run t q xs r h []
  have all (i k w : Bits) :
      (loop f.body q).Acts ⟨frame (input xs) ++ i,frame (unary t) ++ k,frame [] ++ w⟩ n ()
        ⟨i,k,frame y.reverse ++ w⟩ := by
    have ok := test i k w
    rw [List.append_nil] at ok
    exact ok
  refine ⟨10*t+8+(8*t+8)+1+(2*Register.state.width+1+n)+(4*y.length+4),?_,?_⟩
  · unfold cost
    have len : y.length ≤ f.width*t+f.width := f.data_size ..
    omega
  intro i k w
  have a := placed i k w start t
  have d := restored Codec.state q (input xs) i (frame (unary t) ++ k) (frame [] ++ w)
  exact (a.seq
    (d.bind (q := fun q => loop f.body q) (all i k w))).seq (recovered i k w y)

end Writer
end Uxn.ZK.Proof.Tracing
