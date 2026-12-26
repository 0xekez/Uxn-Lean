import ZKVM.Proof.Universal.Normalized

/-! Fold columns directly into a single tree. Resolve a column key and
read a challenge coefficient once per column, then visit every leaf in
order. Only the final compressed word goes through the scalar FRI cache. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry Proximity Transform Uxn.ZK.Proof.Additive
variable {c h k s n : Nat}

private def column (cells : Storage c h k) (out : Outputs c h s) : Key k s → Buffer c h
  | .inl i => cells[i.val]
  | .inr (j,false) => out.pairs[j.val].1
  | .inr (j,true) => out.pairs[j.val].2

private theorem column_eq (cells : Storage c h k) (out : Outputs c h s) (j : Key k s) :
    symbol (column cells out j) = outputsBoard cells out j := by
  rcases j with i | ⟨j,_|_⟩ <;> rfl

/-- Consume the running sum and borrow the column. -/
@[specialize] private def accumulate {A : Type} (step : A → A → A) :
    {d : Nat} → Tree A d → (@& Tree A d) → Tree A d
  | _, .one a, .one b => .one (step a b)
  | _, .pair l r, .pair x y => .pair (accumulate step l x) (accumulate step r y)

private theorem accumulate_get {A : Type} (step : A → A → A)
    (a b : Tree A n) (i : VectorBits n) :
    (accumulate step a b).get i = step (a.get i) (b.get i) := by
  induction a with
  | one => cases b; rfl
  | pair l r il ir =>
    cases b
    simp only [accumulate,Table.get]
    cases i 0 <;> simp only [Bool.false_eq_true,if_false,if_true,il,ir]

/-- Pass the two field operations through the recursion as values.
This keeps reconstruction of the field instance out of the leaf loop. -/
@[noinline,nospecialize] private def addScaled {K : Type} [Add K] [Mul K]
    {d : Nat} (w : K) (acc : Tree (Tree K d) 4) (a : @& Tree (Tree K d) 4) :=
  accumulate (accumulate (fun x y => x+w*y)) acc a

private def appendColumn (w : Scalar c h) (acc : Buffer c h) (a : @& Buffer c h) :=
  addScaled w acc a

private theorem appendColumn_eq (w : Scalar c h) (acc a : Buffer c h) (i : Point h) :
    symbol (appendColumn w acc a) i = symbol acc i + w*symbol a i := by
  simp only [symbol,appendColumn,addScaled,accumulate_get]

private def combineColumns (blind : Buffer c h) (columns : Fin n → Buffer c h)
    (weights : Fin n → Scalar c h) : Buffer c h :=
  Fin.foldl n (fun acc j => appendColumn (weights j) acc (columns j)) blind

private theorem combineColumns_eq (blind : Buffer c h) (columns : Fin n → Buffer c h)
    (weights : Fin n → Scalar c h) (i : Point h) :
    symbol (combineColumns blind columns weights) i =
      symbol blind i + ∑ j, weights j * symbol (columns j) i := by
  induction n with
  | zero => simp [combineColumns]
  | succ n ih =>
    rw [combineColumns,Fin.foldl_succ_last,appendColumn_eq,Fin.sum_univ_castSucc,←add_assoc]
    rw [←ih (fun j => columns j.castSucc) (fun j => weights j.castSucc)]
    rfl

@[noinline] def compressedTree (cells : Storage c h k) (out : Outputs c h s)
    (d : Bits) : Fri.Cached (Scalar c h) (h+4) :=
  let a := d.toArray
  let f := FieldAt c h
  let w := fun i : Fin (k+s*2) => f.encode (fun j => a[f.width*i.val+j.val]?.getD false)
  let x := combineColumns out.blind (fun i => column cells out ((indexKey k s).symm i)) w
  Fri.cache (symbol x)

theorem compressedTree_eq (cells : Storage c h k) (out : Outputs c h s) (d : Bits) :
    compressedTree cells out d =
      compressedFast (outputsBoard cells out) (symbol out.blind) d := by
  unfold compressedTree compressedFast
  apply congrArg Fri.cache
  funext i
  rw [combineColumns_eq,Interleave.mix]
  congr 1
  apply Fintype.sum_equiv (indexKey k s).symm
  intro j
  rw [column_eq,Equiv.apply_symm_apply]
  change _ = (Vector.ofFn _)[j.val] * _
  rw [Vector.getElem_ofFn]

end Uxn.ZK.Proof.Universal.Circuit
