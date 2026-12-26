import ZKVM.Proof.Universal.Bus
import Mathlib.Algebra.Polynomial.Roots

/-! Deterministic meaning before the two Fiat–Shamir challenges.
A memory packet contains address, clock, old and new byte encoded
injectively into the field. A residual is one whole constraint column.
The first challenge follows the base commitment. The second follows
the auxiliary commitment and therefore fixes the residuals as well. -/
namespace Uxn.ZK.Proof.Universal

variable {K : Type} [Field K]

def product (z : K) (xs : List K) : K :=
  (xs.map fun x => z - x).prod

def fold (z : K) : List K → K
  | [] => 0
  | x :: xs => x + z * fold z xs

def ProductLaw (K : Type) [Field K] : Prop :=
  ∀ (xs ys : List K), ¬ xs.Perm ys →
    ∃ bad : Finset K, bad.card ≤ max xs.length ys.length ∧
      ∀ z : K, product z xs = product z ys → z ∈ bad

def CompositionLaw (K : Type) [Field K] : Prop :=
  ∀ {I : Type} (columns : List (I → K)), (∃ f ∈ columns, ∃ i, f i ≠ 0) →
    ∃ bad : Finset K, bad.card < columns.length ∧
      ∀ z : K, (∀ i, fold z (columns.map (· i)) = 0) → z ∈ bad

/-- The local constraints compare the two running products, even when
a challenge hits a factor. There is no inversion or retry. -/
def Accumulates (z : K) : List K → List K → K → K → Prop
  | [], [], prev, last => last = prev
  | x :: xs, r :: rs, prev, last => r = prev * (z - x) ∧ Accumulates z xs rs r last
  | _, _, _, _ => False

def ScanLaw (scan : K → List K → List K) : Prop :=
  (∀ z xs, (scan z xs).length = xs.length ∧ Accumulates z xs (scan z xs) 1 (product z xs)) ∧
  (∀ (z : K) xs rs last, Accumulates z xs rs 1 last → product z xs = last)

end Uxn.ZK.Proof.Universal
