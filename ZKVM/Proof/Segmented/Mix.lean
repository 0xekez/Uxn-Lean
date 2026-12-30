import ZKVM.Proof.Segmented.Coefficients
import ZKVM.Proof.Universal.Wide.Compress

/-! Read one pair of input columns at a time into the native FRI accumulator. -/
namespace Uxn.ZK.Proof.Segmented.Mix
open Universal Proximity Geometry Circuit Transform Streaming Uxn.ZK.Proof.Additive
open private NativeMix.Kernel NativeMix.Kernel.step NativeMix.Kernel.load
  NativeMix.State NativeMix.State.mk NativeMix.State.left NativeMix.State.right
  NativeMix.State.out NativeMix.selectKernel NativeMix.combine NativeMix.start
  NativeMix.push NativeMix.fast NativeMix.evaluate NativeMix.finish
  from ZKVM.Proof.Universal.Wide.Compress

variable {c h k s n : Nat}

private def push (q : NativeMix.Kernel (Scalar c h)) (u : Columns c h k)
    (v : Outputs c h s) (w : Scalar c h) (a : NativeMix.State q) : Key k s → NativeMix.State q :=
  let f := NativeMix.Kernel.step q (NativeMix.Kernel.load q w)
  fun
    | .inl i =>
      let x := u.get i
      NativeMix.State.mk (Transform.zip f (NativeMix.State.left a) x.1)
        (Transform.zip f (NativeMix.State.right a) x.2) (NativeMix.State.out a)
    | .inr (i,b) =>
      let x := v.pairs[i.val]
      NativeMix.State.mk (NativeMix.State.left a) (NativeMix.State.right a)
        (Transform.zip (Transform.zip f) (NativeMix.State.out a) (if b then x.2 else x.1))

private theorem push_eq (q : NativeMix.Kernel (Scalar c h)) (u : Columns c h k)
    (v : Outputs c h s) (w : Scalar c h) (a : NativeMix.State q) (i : Key k s) :
    push q u v w a i = NativeMix.push q u.unpack v w a i := by
  cases i <;> simp only [push,NativeMix.push,Columns.unpack_get]

@[noinline] def compress (p : Setup c h) (u : Columns c h k) (v : Outputs c h s)
    (d : Bits) : Fri.Cached (Scalar c h) (h+4) :=
  let a := d.toArray
  let f := FieldAt c h
  let w := fun i : Fin (k+s*2) => f.encode (fun j => a[f.width*i.val+j.val]?.getD false)
  let q : NativeMix.Kernel (Scalar c h) :=
    NativeMix.selectKernel ((Proximity.required c 0 (h+1+1)-1).log2+1)
  let b := Fin.foldl (k+s*2) (fun a j => push q u v (w j) a ((indexKey k s).symm j))
    (NativeMix.start q v)
  Fri.cache (symbol (NativeMix.evaluate p (NativeMix.finish q b)))

theorem compress_eq (p : Setup c h) (u : Columns c h k) (v : Outputs c h s) (d : Bits) :
    compress p u v d = Streaming.compress p u.unpack v d := by
  rw [NativeMix.fast_eq]
  simp only [compress,NativeMix.fast,NativeMix.combine]
  congr 6
  funext a j
  exact push_eq ..

end Uxn.ZK.Proof.Segmented.Mix
