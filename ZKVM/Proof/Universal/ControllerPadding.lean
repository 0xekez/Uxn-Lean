import ZKVM.Proof.Universal.ControllerSupply

/-! Padding is built by doubling a single held record, then trimming
the suffix reserved for the execution. No table is replicated in a
local polynomial-time computation. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.PageUnit Compute AdjacentAir Geometry Compiler
open Uxn.ZK.Proof.Stream
variable {I : Type} {u : Env I} {e : Uxn.ZK.Proof.Stream.Source I} {c h d : I → Nat}
    {x : I → PublicInput} {y : I → PublicOutput} {ts : I → List Sample}

def Captured (e : Uxn.ZK.Proof.Stream.Source I) (x : I → PublicInput) (ts : I → List Sample) :=
  Stream.Produces e (fun i => records (live (x i) (ts i)))

private theorem head (data : Captured e x ts)
    (path : ∀ i, Console.Path (x i).args (x i).steps (Console.initial (x i)) false (ts i) (y i)) :
    Stream.Produces e (fun i => holdWord (x i) (ts i)) := by
  have v : Stream.Produces e (fun i => pair (pageWord (x i) (Film (x i) (ts i))[0]?)
      (records (live (x i) (ts i)).tail)) := by
    refine Stream.Produces.congr data ?_
    intro i
    have ne := Film.starts (path i)
    unfold live
    cases eq : Film (x i) (ts i) with
    | nil => rw [eq] at ne; cases ne
    | cons => rfl
  have a : Stream.Produces e (fun i => firstWord (x i) (ts i)) := v.first.first
  exact a.pair a

private theorem repeated_size (w : Bits) (n : Nat) :
    (records (List.replicate n w)).length = n*(2*w.length+1) := by
  induction n with
  | zero => simp [records]
  | succ n ih =>
    rw [List.replicate_succ,records,List.flatMap_cons,List.length_append,frame_length]
    unfold records at ih
    rw [ih,Nat.succ_mul n,Nat.add_comm]

private theorem repeated (num : Counter e d) (fits : Fits e.toClock (fun i => 2^d i))
    (word : Stream.Produces e (fun i => holdWord (x i) (ts i))) :
    Stream.Produces e (fun i => records (List.replicate (2^d i) (holdWord (x i) (ts i)))) := by
  let s (i : I) (j : Nat) := records (List.replicate (2^j) (holdWord (x i) (ts i)))
  have initial : Stream.Produces e (fun i => s i 0) := by
    refine (word.pair (Stream.Produces.const e [])).congr fun _ => ?_
    rfl
  refine num.iterate s initial ⟨_,fits.mul (Poly.const (2*1576+1)),?_⟩ ?_
  · intro i j le
    unfold s
    rw [repeated_size,hold_width]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)
  intro J a g j access idx lt prev
  refine (prev.append prev).congr fun i => ?_
  unfold s
  rw [Nat.pow_succ,Nat.mul_two,List.replicate_add,records,records,List.flatMap_append]

private theorem trimmed (w : Bits) {n m : Nat} (le : n ≤ m) :
    (records (List.replicate m w)).drop (records (List.replicate n w)).length =
      records (List.replicate (m-n) w) := by
  conv_lhs =>
    rhs
    rw [← Nat.add_sub_of_le le,List.replicate_add,records,List.flatMap_append]
  exact List.drop_left ..

theorem padded_data (grid : Producer.Grid e u c h)
    (log : Count u (fun i => (x i).logSteps))
    (height : ∀ i, bootClockBits (x i) ≤ h i)
    (path : ∀ i, Console.Path (x i).args (x i).steps (Console.initial (x i)) false (ts i) (y i))
    (data : Captured e x ts) :
    Stream.Produces e (fun i => records (padded (h i) (x i) (ts i))) := by
  have pages := grid.privateRows.mono (g := fun i => 2^(h i-4))
    (fun _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have first := head data path
  have full := repeated (grid.params.counter (grid.height.sub (Count.const _ 4))) pages first
  have needed := repeated (grid.params.counter log) (pages.mono (fun i => room (height i))) first
  refine (((needed.strip full).tail).append data).congr fun i => ?_
  rw [List.tail_cons,trimmed _ (show 2^(x i).logSteps ≤ 2^(h i-4) from room (height i))]
  exact (List.flatMap_append ..).symm

end Uxn.ZK.Proof.Universal.Controller.Compact
