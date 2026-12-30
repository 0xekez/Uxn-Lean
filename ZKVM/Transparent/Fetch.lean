import ZKVM.Transparent.Rotate

/-! A reference client making exactly the private tape's worth of
queries. Only this analysis uses a materialized oracle transcript. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Oracles
open Proof.Seed (read)

variable (f : Nat → Bits) (l : Nat)

def fetch : Nat → Client Coins
  | 0 => .done (fun _ => false)
  | j+1 => (fetch j).bind fun r => .ask (f j) none fun b =>
    .done (fun i => if i = j then b else r i)

theorem fetch_calls : Calls l (fetch f l) := by
  induction l with
  | zero => exact .done ..
  | succ j ih => exact ih.bind fun _ => .ask _ _ fun _ => .done ..

theorem fetch_read : (fetch f l).ReadOnly := by
  induction l with
  | zero => exact .done _
  | succ j ih => exact ih.bind fun _ => .ask _ fun _ => .done _

theorem fetch_exact (H : Oracle) :
    ∀ j < l, read H (fetch f l) j = H (f j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    intro j lt
    rw [fetch,read_bind]
    change (if j = l then H (f l) else read H (fetch f l) j) = H (f j)
    split
    · subst j; rfl
    · exact ih j (by omega)

theorem fresh (g : Proof.Oracle)
    (disjoint : ∀ i < l, g.table.lookup (f i) = none)
    (distinct : ∀ i < l, ∀ j < l, f i = f j → i = j) :
    let a := (fetch f l).run reference g
    (∀ j < l, a.1 j = g.tape j) ∧ (∀ j, a.2.tape j = g.tape (l+j)) ∧
      ∀ k, (∀ j < l, k ≠ f j) → a.2.table.lookup k = g.table.lookup k := by
  induction l with
  | zero => exact ⟨by simp,by simp [fetch,Tree.run],fun _ _ => rfl⟩
  | succ l ih =>
    obtain ⟨same,shift,prior⟩ := ih (fun j h => disjoint _ (by omega))
      (fun i hi j hj => distinct i (by omega) j (by omega))
    let a := (fetch f l).run reference g
    have free : a.2.table.lookup (f l) = none :=
      (prior _ (fun j hj eq => (Nat.ne_of_lt hj) (distinct j (by omega) l (by omega) eq.symm))).trans
        (disjoint _ (Nat.lt_succ_self l))
    have hit : a.2.answer (f l) none =
        (g.tape l,⟨a.2.tape ∘ Nat.succ,(f l,g.tape l)::a.2.table⟩) := by
      have h : a.2.tape 0 = g.tape l := shift 0
      simp only [Proof.Oracle.answer,free,h,Option.getD_none]
    rw [fetch,Tree.run_bind]
    change (∀ j < l+1, (if j = l then (a.2.answer (f l) none).1 else a.1 j) = g.tape j) ∧
      (∀ j, (a.2.answer (f l) none).2.tape j = g.tape (l+1+j)) ∧
      ∀ k, (∀ j < l+1, k ≠ f j) → (a.2.answer (f l) none).2.table.lookup k = g.table.lookup k
    rw [hit]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      split
      · subst j; rfl
      · exact same j (by omega)
    · intro j
      rw [show l+1+j = l+(j+1) by omega]
      exact shift (j+1)
    · intro k ne
      simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr (ne l (by omega))]
      exact prior _ (fun j hj => ne j (by omega))

def guess (n : Nat) (k : Bits) := (k.drop (32+3+(n+1))).take (3*n)

theorem extract {d n : Nat} {seed : Bits} (size : seed.length = 3*n) (big : 32 ≤ d)
    (i : Nat) : guess n (key d (tag n seed) i) = seed := by
  have len : ((Proof.Compute.digits d i).take 32 ++ [false,false,true] ++ Code.bits n).length =
      32+3+(n+1) := by
    simp [Proof.Privacy.nat_length,min_eq_left big]
    omega
  simp only [guess,key,index,tag,← List.append_assoc]
  rw [List.append_assoc _ seed,List.drop_left' len,List.take_left' size]

end Uxn.ZK.Transparent.Expanded
