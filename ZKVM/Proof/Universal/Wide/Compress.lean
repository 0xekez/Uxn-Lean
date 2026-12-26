import ZKVM.Proof.Universal.Streaming.Compress
import ZKVM.Proof.Universal.Wide.Transform

/-! The trace columns are mixed before evaluation. Keep both running
coefficient sums and the quotient sum in native lanes. The challenge
is converted once per column and the result once per final cell. -/
namespace Uxn.ZK.Proof.Universal.Streaming.NativeMix
open Proximity Geometry Circuit Transform Uxn.ZK.Proof.Additive Wide
open private Streaming.mix from ZKVM.Proof.Universal.Streaming.Compress
open private Circuit.appendColumn Circuit.addScaled Circuit.accumulate_get from ZKVM.Proof.Universal.Compressed

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private structure Kernel (K : Type) [Field K] where
  U : Type
  load : K → U
  save : U → K
  step : U → U → K → U
  same : ∀ x, save (load x) = x
  exactStep : ∀ w a b, save (step (load w) a b) = save a + w*b

private abbrev F (i : Nat) := (Binary.Packed.binary (Binary.Packed.correct i)).K

private def native : Kernel (F 9) where
  U := W512
  load := W512.ofBits
  save := W512.bits
  step w a b := a.xor (w.full (W512.ofBits b))
  same := W512.bits_ofBits
  exactStep w a b := by
    refine (W512.xor_eq a _).trans ?_
    exact congrArg (BitVec.xor a.bits) ((W512.full_eq _ _).trans
      (congrArg₂ (Binary.Packed.ops 9).mul (W512.bits_ofBits w) (W512.bits_ofBits b)))

private def selectKernel (i : Nat) : Kernel (F i) :=
  if h : i = 9 then h.symm ▸ native
  else ⟨F i,id,id,fun w a b => a+w*b,fun _ => rfl,fun _ _ _ => rfl⟩

variable {A B : Type} {d c h k s n : Nat}

private def convert (f : A → B) : {d : Nat} → Tree A d → Tree B d
  | _, .one x => .one (f x)
  | _, .pair l r => .pair (convert f l) (convert f r)

private theorem convert_get (f : A → B) (x : Tree A d) (i : VectorBits d) :
    (convert f x).get i = f (x.get i) := by
  induction x with
  | one => rfl
  | pair l r il ir =>
    simp only [convert,Table.get]
    cases i 0 <;> simp only [Bool.false_eq_true,if_false,if_true,il,ir]

variable (q : Kernel (Scalar c h))

private abbrev Col := Tree q.U (Constraint.dim 0 (h+1))

private structure State where
  left : Col q
  right : Col q
  out : Tree (Col q) 4

private def finish (a : State q) : SumState c h :=
  ⟨(convert q.save a.left,convert q.save a.right),convert (convert q.save) a.out⟩

private def start (v : Outputs c h s) : State q :=
  let z := convert q.load (PointPlan.zero (Constraint.dim 0 (h+1)))
  ⟨z,z,convert (convert q.load) v.blind⟩

private theorem start_eq (v : Outputs c h s) :
    finish q (start q v) =
      let z := PointPlan.zero (K := Scalar c h) (Constraint.dim 0 (h+1))
      SumState.mk (z,z) v.blind := by
  have e (x : Cells c h) : convert q.save (convert q.load x) = x := by
    apply Transform.ext
    intro i
    rw [convert_get,convert_get,q.same]
  simp only [finish,start,e]
  congr 1
  apply Transform.ext
  intro i
  rw [convert_get,convert_get,e]

private def push (u : Coefficients c h k) (v : Outputs c h s) (w : Scalar c h)
    (a : State q) : Key k s → State q :=
  let f := q.step (q.load w)
  fun
    | .inl i =>
      ⟨Transform.zip f a.left u[i.val].1,Transform.zip f a.right u[i.val].2,a.out⟩
    | .inr (i,b) =>
      let x := v.pairs[i.val]
      ⟨a.left,a.right,Transform.zip (Transform.zip f) a.out (if b then x.2 else x.1)⟩

private theorem push_eq (u : Coefficients c h k) (v : Outputs c h s) (w : Scalar c h)
    (a : State q) (j : Key k s) :
    finish q (push q u v w a j) = update u v w (finish q a) j := by
  have e (x : Col q) (y : Cells c h) :
      convert q.save (Transform.zip (q.step (q.load w)) x y) =
        PointPlan.add w (convert q.save x) y := by
    apply Transform.ext
    intro i
    rw [convert_get,zip_get,q.exactStep,PointPlan.add,Circuit.accumulate_get,convert_get]
  rcases j with i | ⟨i,b⟩
  · simp only [finish,push,update,e]
  · simp only [finish,push,update,Circuit.appendColumn,Circuit.addScaled]
    congr 1
    apply Transform.ext
    intro t
    rw [convert_get,zip_get,Circuit.accumulate_get,convert_get]
    apply Transform.ext
    intro i
    rw [convert_get,zip_get,q.exactStep,Circuit.accumulate_get,convert_get]

private def combine (u : Coefficients c h k) (v : Outputs c h s) (keys : Fin n → Key k s)
    (w : Fin n → Scalar c h) : State q :=
  Fin.foldl n (fun a j => push q u v (w j) a (keys j)) (start q v)

private theorem combine_eq (u : Coefficients c h k) (v : Outputs c h s) (keys : Fin n → Key k s)
    (w : Fin n → Scalar c h) :
    finish q (combine q u v keys w) = Streaming.mix u v keys w := by
  induction n with
  | zero => exact start_eq q v
  | succ n ih =>
    rw [combine,Streaming.mix,Fin.foldl_succ_last,Fin.foldl_succ_last,push_eq]
    exact congrArg (fun a => update u v (w (Fin.last n)) a (keys (Fin.last n)))
      (ih (fun j => keys j.castSucc) (fun j => w j.castSucc))

private def evaluate (p : Setup c h) (a : SumState c h) : Buffer c h :=
  Table.build fun i =>
    let t := p.targets.get i
    Transform.zip (· + ·) (wordInverse t.2 t.1 a.input.1 a.input.2) (a.output.get i)

private theorem evaluate_eq (p : Setup c h) (a : SumState c h) :
    evaluate p a = a.evaluate p := by
  simp only [evaluate,SumState.evaluate,transform,wordInverse_eq]

@[noinline] private def fast (p : Setup c h) (u : Coefficients c h k) (v : Outputs c h s)
    (d : Bits) : Fri.Cached (Scalar c h) (h+4) :=
  let a := d.toArray
  let f := FieldAt c h
  let w := fun i : Fin (k+s*2) => f.encode (fun j => a[f.width*i.val+j.val]?.getD false)
  let q : Kernel (Scalar c h) := selectKernel ((Proximity.required c 0 (h+1+1)-1).log2+1)
  let b := finish q (combine q u v (indexKey k s).symm w)
  Fri.cache (symbol (evaluate p b))

@[csimp] theorem fast_eq : @compress = @fast := by
  funext c h k s p u v d
  simp only [compress,fast,evaluate_eq]
  erw [combine_eq]

end Uxn.ZK.Proof.Universal.Streaming.NativeMix
