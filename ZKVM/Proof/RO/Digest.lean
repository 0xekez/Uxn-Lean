import ZKVM.Proof.RO.BlockBound
import ZKVM.Proof.RO.Machine

/-!
A variable-length digest in the specification's oracle. All bits are
read in request order. Agreement of two observed digests
at different frames is evidence of a collision in that same history.
-/
namespace Uxn.ZK.Proof.RO.Block
open private Batch.ask_cons Batch.ask_length from ZKVM.Proof.RO.Machine

def digest (n : Nat) (s : Bits) := Batch.ask (Batch.requests s 0 n)

def Observed (t : History) (n : Nat) (s d : Bits) :=
  d.length = n ∧ ∀ i < n, t.lookup (key s i) = d[i]?

private theorem ask_reads (ks : List Bits) : Reads ks.length (Batch.ask ks) := by
  induction ks with
  | nil => exact .result ([] : Bits) _
  | cons k ks ih =>
    rw [Batch.ask,List.length_cons,show ks.length + 1 = 1 + ks.length by omega]
    exact (Reads.single k).bind fun _ => ih.bind fun _ => .result _ 0

theorem digest_reads (n : Nat) (s : Bits) : Reads n (digest n s) :=
  (ask_reads _).weaken (by simp [Batch.requests])

private theorem answer (ks : List Bits) (h : Oracle) (i : Nat) (k : Bits)
    (atKey : ks[i]? = some k) :
    (Batch.ask ks h).2.table.lookup k = (Batch.ask ks h).1[i]? := by
  induction ks generalizing h i with
  | nil => simp at atKey
  | cons s ks ih =>
    rw [Batch.ask_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atKey
      subst k
      have saved : (bit s h).2.table.lookup s = some (bit s h).1 := by
        simp only [bit,Oracle.answer]
        cases eq : h.table.lookup s <;> simp [eq]
      exact ((ask_reads ks).stable _).1 _ _ saved
    | succ i => exact ih _ i atKey

theorem observed (n : Nat) (s : Bits) (h : Oracle) :
    Observed (digest n s h).2.table n s (digest n s h).1 := by
  unfold digest
  refine ⟨by rw [Batch.ask_length]; simp [Batch.requests],?_⟩
  intro i hi
  exact answer _ h i _ (by simp [Batch.requests,hi])

theorem Observed.extend {n : Nat} {s d : Bits} {g h : Oracle}
    (seen : Observed h.table n s d) (ext : Extends h g) : Observed g.table n s d := by
  refine ⟨seen.1,?_⟩
  intro i hi
  rw [getElem?_pos d i (hi.trans_eq seen.1.symm)]
  exact ext _ _ ((seen.2 i hi).trans (getElem?_pos d i (hi.trans_eq seen.1.symm)))

theorem Observed.unique {n : Nat} {s u d : Bits} {t : History} (a : Observed t n s d)
    (b : Observed t n u d) (clean : ¬ Collision n t) : s = u := by
  by_contra neq
  apply clean
  refine ⟨s,u,neq,?_⟩
  intro i hi
  have read := getElem?_pos d i (hi.trans_eq a.1.symm)
  exact ⟨_,(a.2 i hi).trans read,(b.2 i hi).trans read⟩

end Uxn.ZK.Proof.RO.Block
