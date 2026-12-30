import ZKVM.Transparent.Series
import ZKVM.Transparent.ScaleMix
import ZKVM.Transparent.GridCache

/-! Mix the trace, low quotient and high quotient separately. They have
different interpolation plans. Within each family the inverse transform
is linear, so only the three sums ever need evaluation on the public grid. -/
namespace Uxn.ZK.Transparent.Series
open Proof.Universal
open Proof.Universal.Geometry
open Proof.Universal.Circuit
open Proof.Universal.Transform
open Proof.Universal.Streaming
open Proof.Universal.Streaming.PointPlan (add)
open Proof.Additive (Table Label select localIndex)
open Proof.Segmented (Columns)
open private NativeMix.convert NativeMix.convert_get from ZKVM.Proof.Universal.Wide.Compress
open private Proof.Universal.Circuit.column Proof.Universal.Circuit.accumulate_get
  Proof.Universal.Circuit.combineColumns_eq from ZKVM.Proof.Universal.Compressed

variable {c h k s n : Nat}
variable (p : Setup c h) (x y : Pair c h) (w : Scalar c h) (i : Point h)

private def value := symbol (grid p x) i

private theorem linear :
    value p (add w x.1 y.1,add w x.2 y.2) i = value p x i + w * value p y i := by
  simp only [value,symbol,grid,Table.get_build,sample,wordInverse_eq]
  erw [← Streaming.PointPlan.read_eq,Streaming.PointPlan.read_add,
    Streaming.PointPlan.read_eq,Streaming.PointPlan.read_eq]

private def zero (c h : Nat) : Pair c h :=
  let z := Streaming.PointPlan.zero (K := Scalar c h) (Proof.Constraint.dim 0 (h+1))
  (z,z)

private theorem zero_value : value p (zero c h) i = 0 := by
  simp only [value,zero,symbol,grid,Table.get_build,sample,wordInverse_eq]
  erw [← Streaming.PointPlan.read_eq,Streaming.PointPlan.read_zero]

variable (q : ScaleMix.Kernel (Scalar c h))

private abbrev Acc := Tree (ScaleMix.Kernel.U q) (Proof.Constraint.dim 0 (h+1))

private def load (x : Pair c h) : Acc q × Acc q :=
  let f := ScaleMix.Kernel.load q
  (NativeMix.convert f x.1,NativeMix.convert f x.2)

private def save (a : Acc q × Acc q) : Pair c h :=
  let f := ScaleMix.Kernel.save q
  (NativeMix.convert f a.1,NativeMix.convert f a.2)

private def step (w : Scalar c h) (a : Acc q × Acc q) (x : Pair c h) : Acc q × Acc q :=
  let f := ScaleMix.Kernel.step q (ScaleMix.Kernel.prepare q w)
  (Transform.zip f a.1 x.1,Transform.zip f a.2 x.2)

private theorem save_load (x : Pair c h) : save q (load q x) = x := by
  have eq (t : Cells c h) :
      NativeMix.convert (ScaleMix.Kernel.save q)
        (NativeMix.convert (ScaleMix.Kernel.load q) t) = t := by
    apply Transform.ext
    intro j
    rw [NativeMix.convert_get,NativeMix.convert_get,ScaleMix.Kernel.same]
  simp only [save,load,eq]

private theorem save_step (a : Acc q × Acc q) (x : Pair c h) :
    value p (save q (step q w a x)) i =
      value p (save q a) i + w*value p x i := by
  have eq (b : Acc q) (t : Cells c h) :
      NativeMix.convert (ScaleMix.Kernel.save q)
        (Transform.zip (ScaleMix.Kernel.step q (ScaleMix.Kernel.prepare q w)) b t) =
      add w (NativeMix.convert (ScaleMix.Kernel.save q) b) t := by
    apply Transform.ext
    intro j
    rw [NativeMix.convert_get,zip_get,ScaleMix.Kernel.exactStep,
      add,Proof.Universal.Circuit.accumulate_get,NativeMix.convert_get]
  rw [← linear]
  simp only [step,save,eq]

private structure Sums where
  trace : Acc q × Acc q
  low : Acc q × Acc q
  high : Acc q × Acc q

variable (u : Columns c h k) (d : Result c h s)

private def push (w : Scalar c h) (a : Sums q) : Key k s → Sums q
  | .inl j => {a with trace := step q w a.trace (u.get j)}
  | .inr (j,false) => {a with low := step q w a.low d.pairs[j.val].1.get}
  | .inr (j,true) => {a with high := step q w a.high d.pairs[j.val].2.get}

private def total (a : Sums q) :=
  value p (save q a.trace) i + value d.left (save q a.low) i + value d.right (save q a.high) i

private def term (j : Key k s) :=
  symbol (Proof.Universal.Circuit.column (dense p u.unpack) (expand p d) j) i

private theorem push_eq (a : Sums q) (j : Key k s) :
    total p i q d (push q u d w a j) = total p i q d a + w*term p i u d j := by
  rcases j with j|⟨j,_|_⟩
  · simp only [total,push,save_step,term,Proof.Universal.Circuit.column,dense,
      Vector.getElem_ofFn,Columns.unpack_get]
    rw [add_right_comm _ (w*_) _,add_right_comm _ (w*_) _]
    have same (x : Pair c h) : sample p x = transform p x := by
      funext j
      rw [sample,wordInverse_eq]
      rfl
    simp only [value,grid,same]
  · simp only [total,push,save_step,term,Proof.Universal.Circuit.column,expand,Vector.getElem_ofFn]
    rw [← add_assoc,add_right_comm _ (w*_) _]
    rfl
  · simp only [total,push,save_step,term,Proof.Universal.Circuit.column,expand,Vector.getElem_ofFn]
    rw [← add_assoc]
    rfl

private def merge (a b : Sums q) : Sums q :=
  ⟨step q 1 a.trace (save q b.trace),step q 1 a.low (save q b.low),step q 1 a.high (save q b.high)⟩

private theorem merge_eq (a b : Sums q) :
    total p i q d (merge q a b) = total p i q d a + total p i q d b := by
  simp only [merge,total,save_step,one_mul]
  ac_rfl

private def empty : Sums q :=
  let z := load q (zero c h)
  ⟨z,z,z⟩

private theorem empty_eq : total p i q d (empty q) = 0 := by
  simp only [empty,total,save_load,zero_value,zero_add]

variable (keys : Fin n → Key k s) (weights : Fin n → Scalar c h)

/-- Split disjoint column ranges. Exactly one range owns the blinding word. -/
private def reduce : Nat → List (Fin n) → Sums q → Sums q
  | 0, js, a => js.foldl (fun b j => push q u d (weights j) b (keys j)) a
  | t+1, js, a =>
    let size := js.length/2
    let right := Task.spawn fun _ => reduce t (js.drop size) (empty q)
    merge q (reduce t (js.take size) a) right.get

private theorem reduce_eq (t : Nat) (js : List (Fin n)) (a : Sums q) :
    total p i q d (reduce q u d keys weights t js a) =
      total p i q d a + (js.map fun j => weights j * term p i u d (keys j)).sum := by
  induction t generalizing a js with
  | zero =>
    simp only [reduce]
    induction js generalizing a with
    | nil => simp
    | cons j js ih =>
      rw [List.foldl_cons,ih,push_eq,List.map_cons,List.sum_cons,add_assoc]
  | succ t ih =>
    rw [reduce,merge_eq,ih,Task.spawn,ih,empty_eq,zero_add,add_assoc,← List.sum_append,
      ← List.map_append,List.take_append_drop]

/-- Each worker keeps three pairs of coefficient trees. This cap
uses half the concurrent column count of the shifted row phase. -/
def mixDepth (h : Nat) := min 3 (21-h)

theorem mixCount (h : Nat) :
    2^mixDepth h * 2^h ≤ 2^max 21 h := by
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold mixDepth
  omega

private def combine : Sums q :=
  let z := load q (zero c h)
  reduce q u d keys weights (mixDepth h) (List.finRange n) ⟨load q d.blind,z,z⟩

private theorem combine_eq :
    total p i q d (combine q u d keys weights) =
      symbol (expand p d).blind i + ∑ j, weights j * term p i u d (keys j) := by
  rw [combine,reduce_eq,← List.ofFn_eq_map,List.sum_ofFn]
  simp only [total,save_load,zero_value,add_zero]
  rfl

@[noinline] private def evaluate (a : Sums q) : Fri.Cached (Scalar c h) (h+4) :=
  let input := save q a.trace
  let low := save q a.low
  let high := save q a.high
  GridCache.build fun b =>
    Transform.zip (· + ·) (Transform.zip (· + ·) (sample p input b) (sample d.left low b))
      (sample d.right high b)

private theorem evaluate_eq (a : Sums q) :
    evaluate p q d a = Fri.cache (fun i => total p i q d a) := by
  rw [evaluate,GridCache.build_eq]
  apply congrArg Fri.cache
  funext i
  simp only [symbol,Table.get_build,zip_get,total,value,grid]

@[noinline] def compress (bits : Bits) : Fri.Cached (Scalar c h) (h+4) :=
  let a := bits.toArray
  let f := FieldAt c h
  let weights := fun i : Fin (k+s*2) => f.encode (fun j => a[f.width*i.val+j.val]?.getD false)
  let q : ScaleMix.Kernel (Scalar c h) :=
    ScaleMix.select ((Proof.Proximity.required c 0 (h+1+1)-1).log2+1) h
  evaluate p q d (combine q u d (indexKey k s).symm weights)

theorem compress_eq (bits : Bits) :
    compress p u d bits = Proof.Segmented.Mix.compress p u (expand p d) bits := by
  rw [Proof.Segmented.Mix.compress_eq,Streaming.compress_eq]
  unfold compress compressedTree
  erw [evaluate_eq]
  apply congrArg Fri.cache
  funext i
  erw [combine_eq,Proof.Universal.Circuit.combineColumns_eq]
  rfl

end Uxn.ZK.Transparent.Series
