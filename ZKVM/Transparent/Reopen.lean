import ZKVM.Transparent.Columns

/-! For each narrow commitment the same layer admits two readers.
Only its root and Fiat–Shamir response are needed during the folds.
The second reader serves the final list of requested openings. -/
namespace Uxn.ZK.Transparent.Series
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Circuit
open Proof.Protocol (Layer)
open Proof.Proximity (Address Batch resize)
open Proof.Additive (Label board)

structure Commitment where
  first : Layer
  reopen : List Address → Nat → Layer
  same : ∀ qs pos, reopen qs pos = first

private def points (h : Nat) (qs : List Address) (pos : Nat) : Array (Point h) :=
  (qs.filterMap fun a => if a.position = pos then some (resize (h+4) a.index) else none).toArray

variable {c h k s : Nat} (n id : Nat) (x : Fin k → Label → Cells c h)
  (salt : Point h → Bits) (extra : Nat) (ls : List Layer)

@[noinline] def commit : Commitment :=
  let tree := nodes n id x salt
  ⟨Compact.publish publicHash n id tree (payload x salt) extra [] ls,
    fun qs pos => layer n id x salt (points h qs pos) tree extra ls,
    fun _ _ => layer_eq ..⟩

theorem first_eq :
    (commit n id x salt extra ls).first =
      Compact.send publicHash n ls (draft id extra [] (matrix x) salt) := by
  rw [← send_eq n id x salt #[],layer_eq]
  rfl

variable (p : Streaming.Setup c h) (y : Streaming.Coefficients c h k) (d : Result c h s)

def auxiliary (j : Fin k) := sample p y[j.val]

theorem auxiliary_eq : matrix (auxiliary p y) = board (Streaming.auxiliary p y) := by
  funext j i
  simp only [matrix,auxiliary,sample,board,Streaming.auxiliary,Stripe.generate_eq,
    Vector.getElem_ofFn,Proof.Additive.Table.get_build]

theorem matrix_eq : matrix (values p d) = Streaming.commitBoard (expand p d) :=
  funext fun j => funext (values_eq p d j)

variable {r : Nat} (v : Fri.Plan (FieldAt c h) n r (h+1))
  (q a : Commitment) (b : Layer)

private theorem suffix (j : Nat) (le : j ≤ h+1) (ls : List Layer) (w : Fri.Point j → Scalar c h) :
    let z := Compact.foldLayers publicHash n c h j le (ls ++ [q.first,a.first,b]) w
    ∃ xs, z.layers = xs ++ [q.first,a.first,b] := by
  induction j generalizing ls with
  | zero => exact ⟨ls,rfl⟩
  | succ j ih =>
    rw [Compact.foldLayers]
    exact ih _ (_::ls) _

def reopen (z : Batch) : Batch :=
  let qs := v.requests z.messages z.final.reply
  let len := z.layers.length
  let groups := z.layers.dropLast.dropLast.dropLast
  ⟨z.final,groups ++ [q.reopen qs (len-2),a.reopen qs (len-1),b]⟩

theorem reopen_eq (w : Fri.Point (h+1) → Scalar c h) :
    let z := Compact.foldLayers publicHash n c h (h+1) le_rfl [q.first,a.first,b] w
    reopen n v q a b z = z := by
  intro z
  obtain ⟨xs,hx⟩ : ∃ xs, z.layers = xs ++ [q.first,a.first,b] := suffix (c := c) (h := h) n q a b (h+1) le_rfl [] w
  have last : z.layers.dropLast.dropLast.dropLast ++ [q.first,a.first,b] = z.layers := by
    rw [hx]
    simp
  simp only [reopen,Commitment.same,last]

end Uxn.ZK.Transparent.Series
