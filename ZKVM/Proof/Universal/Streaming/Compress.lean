import ZKVM.Proof.Universal.Streaming.Coefficients

/-! Mix trace columns in the coefficient basis. Only the single mixed
word and the relatively few quotient columns need a dense public grid
during the last round. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive

open private Circuit.accumulate Circuit.accumulate_get Circuit.appendColumn
  Circuit.appendColumn_eq Circuit.column Circuit.combineColumns_eq from ZKVM.Proof.Universal.Compressed

namespace PointPlan
variable {K : Type} [Field K] {d : Nat}

@[noinline,nospecialize] def add (w : K) (acc : Tree K d) (x : @& Tree K d) : Tree K d :=
  Circuit.accumulate (fun a b => a+w*b) acc x

def zero : (d : Nat) → Tree K d
  | 0 => .one 0
  | l+1 => let t := zero l; .pair t t

theorem read_add (r w : K) (p : Path K d) (a b x y : Tree K d) :
    read r p (add w a x) (add w b y) = read r p a b + w*read r p x y := by
  unfold add
  induction p with
  | endAt =>
    cases a; cases b; cases x; cases y
    simp only [Circuit.accumulate,read]
    ring
  | step t p ih =>
    cases a; cases b; cases x; cases y
    simp only [Circuit.accumulate,read,ih]
    ring

theorem read_zero (r : K) (p : Path K d) : read r p (zero d) (zero d) = 0 := by
  induction p <;> simp [read,zero, *]

end PointPlan

variable {c h k s n : Nat}

/-- The first two components live in the coefficient basis. The last
one accumulates columns already available across all public cosets. -/
structure SumState (c h : Nat) where
  input : Pair c h
  output : Buffer c h

def SumState.evaluate (p : Setup c h) (u : SumState c h) : Buffer c h :=
  Table.build fun t => Transform.zip (· + ·) (transform p u.input t) (u.output.get t)

private theorem evaluate_at (p : Setup c h) (u : SumState c h) (i : Point h) :
    symbol (u.evaluate p) i =
      let t := p.targets.get (select i)
      PointPlan.read t.2 (PointPlan.path t.1 (localIndex i)) u.input.1 u.input.2 +
        symbol u.output i := by
  simp only [SumState.evaluate,transform,symbol,Table.get_build,zip_get,PointPlan.read_eq]

def update (u : Coefficients c h k) (v : Outputs c h s) (w : Scalar c h)
    (a : SumState c h) : Key k s → SumState c h
  | .inl i =>
    ⟨(PointPlan.add w a.input.1 u[i.val].1,PointPlan.add w a.input.2 u[i.val].2),a.output⟩
  | .inr (i,b) =>
    let x := v.pairs[i.val]
    ⟨a.input,Circuit.appendColumn w a.output (if b then x.2 else x.1)⟩

theorem update_eq (p : Setup c h) (u : Coefficients c h k) (v : Outputs c h s)
    (w : Scalar c h) (a : SumState c h) (j : Key k s) (i : Point h) :
    symbol ((update u v w a j).evaluate p) i =
      symbol (a.evaluate p) i + w*symbol (Circuit.column (dense p u) v j) i := by
  rcases j with j | ⟨j,_|_⟩
  · simp only [evaluate_at,update,PointPlan.read_add]
    simp only [Circuit.column,dense,Vector.getElem_ofFn,PointPlan.read_eq,symbol,Table.get_build,transform]
    rw [add_right_comm]
  · simp only [evaluate_at,update,Bool.false_eq_true,if_false,Circuit.column,Circuit.appendColumn_eq,
      add_assoc]
  · simp only [evaluate_at,update,if_true,Circuit.column,Circuit.appendColumn_eq,add_assoc]

private def mix (u : Coefficients c h k) (v : Outputs c h s) (keys : Fin n → Key k s)
    (w : Fin n → Scalar c h) : SumState c h :=
  let z := PointPlan.zero (K := Scalar c h) (Constraint.dim 0 (h+1))
  Fin.foldl n (fun a j => update u v (w j) a (keys j)) ⟨(z,z),v.blind⟩

private theorem mix_eq (p : Setup c h) (u : Coefficients c h k) (v : Outputs c h s)
    (keys : Fin n → Key k s) (w : Fin n → Scalar c h) (i : Point h) :
    symbol ((mix u v keys w).evaluate p) i = symbol v.blind i +
      ∑ j, w j * symbol (Circuit.column (dense p u) v (keys j)) i := by
  induction n with
  | zero => simp [mix,evaluate_at,PointPlan.read_zero]
  | succ n ih =>
    rw [mix,Fin.foldl_succ_last,update_eq,Fin.sum_univ_castSucc,← add_assoc,
      ← ih (fun j => keys j.castSucc) (fun j => w j.castSucc)]
    rfl

@[noinline] def compress (p : Setup c h) (u : Coefficients c h k) (v : Outputs c h s)
    (d : Bits) : Fri.Cached (Scalar c h) (h+4) :=
  let a := d.toArray
  let f := FieldAt c h
  let w := fun i : Fin (k+s*2) => f.encode (fun j => a[f.width*i.val+j.val]?.getD false)
  let b := mix u v (indexKey k s).symm w
  Fri.cache (symbol (b.evaluate p))

theorem compress_eq (p : Setup c h) (u : Coefficients c h k) (v : Outputs c h s) (d : Bits) :
    compress p u v d = compressedTree (dense p u) v d := by
  unfold compress compressedTree
  apply congrArg Fri.cache
  funext i
  rw [mix_eq,Circuit.combineColumns_eq]

end Uxn.ZK.Proof.Universal.Streaming
