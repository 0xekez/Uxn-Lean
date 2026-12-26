import ZKVM.Proof.Compute.Iterate

/-! Unary arithmetic on polynomially bounded counters. -/
namespace Uxn.ZK.Proof.Compute
variable {I : Type} {e : Env I} {m n : I → Nat} {x : I → Bits} {b : I → Bool}

theorem Computes.drop (v : Computes e x) (a : Count e n) :
    Computes e (fun i => (x i).drop (n i)) := by
  refine a.iterate (fun i t => (x i).drop t) (by simpa using v)
    ⟨_,v.small,fun _ _ _ => by simp⟩ ?_
  intro J d f t _ _ _ acc
  exact acc.tail.congr fun _ => List.tail_drop

theorem Count.sub (a : Count e n) (v : Count e m) : Count e (fun i => n i-m i) :=
  (a.drop v).congr fun i => by simp [unary]

theorem Count.mul (a : Count e n) (v : Count e m) : Count e (fun i => n i*m i) := by
  refine a.iterate (fun i t => unary (t*m i)) (by simpa using Count.const e 0)
    ⟨_,a.bound.mul v.bound,fun i j le => ?_⟩ ?_
  · rw [unary_length]
    exact Nat.mul_le_mul_right _ le
  intro J d f t access _ _ acc
  exact (Count.add acc (v.pull access)).congr fun _ => by simp [Nat.succ_mul]

theorem Count.le (a : Count e n) (v : Count e m) :
    Bit e (fun i => decide (n i ≤ m i)) :=
  (a.sub v).zero.congr fun i => by
    simp
    exact Bool.eq_iff_iff.mpr (by simp [Nat.sub_eq_zero_iff_le])

theorem Count.lt (a : Count e n) (v : Count e m) :
    Bit e (fun i => decide (n i < m i)) := a.succ.le v

theorem Count.eq (a : Count e n) (v : Count e m) :
    Bit e (fun i => decide (n i = m i)) := by
  refine ((a.le v).binary (v.le a) (· && ·)).congr fun i => ?_
  simp [le_antisymm_iff]

theorem Bit.select (h : Bit e b) (a : Count e n) (v : Count e m) :
    Count e (fun i => if b i then n i else m i) :=
  (h.ite a v).congr fun i => by dsimp only; cases b i <;> rfl

theorem Count.min (a : Count e n) (v : Count e m) : Count e (fun i => min (n i) (m i)) :=
  ((a.le v).select a v).congr fun _ => by simp [min_def]

theorem Count.max (a : Count e n) (v : Count e m) : Count e (fun i => max (n i) (m i)) :=
  ((a.le v).select v a).congr fun _ => by simp [max_def]

theorem Computes.take (v : Computes e x) (a : Count e n) :
    Computes e (fun i => (x i).take (n i)) := by
  refine (v.reverse.drop (v.length.sub a)).reverse.congr fun i => ?_
  simp only [List.drop_reverse,List.reverse_reverse]
  by_cases h : n i ≤ (x i).length
  · rw [Nat.sub_sub_self h]
  · rw [Nat.sub_eq_zero_of_le (by omega : (x i).length ≤ n i),Nat.sub_zero,List.take_length,
      List.take_of_length_le (by omega)]

theorem Computes.atBit (v : Computes e x) (a : Count e n) (fallback : Bool := false) :
    Bit e (fun i => (x i)[n i]?.getD fallback) :=
  ((v.drop a).head (fun z => z.getD fallback)).congr fun i => by simp

end Uxn.ZK.Proof.Compute
