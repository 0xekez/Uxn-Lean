import ZKVM.Proof.DecoderMachine.Scalar
import ZKVM.Proof.TreeMachine.Chunk

/-! A verifier candidate for a Rice-coded path field. Truncated
candidates are harmless because the machine checks canonical bytes
after parsing. Even a malformed quotient is bounded by input length. -/
namespace Uxn.ZK.Proof.Decoding
open Compute Serial.Chunk

def chunk : Parser Bits where
  put := Serial.Form.chunk.put
  view := id
  get s :=
    let (q,t) := nat.get s
    let n := size q t
    ((t.drop 8).take n,(t.drop 8).drop n)
  read x s := by
    have put : Serial.Form.chunk.put x = nat.put (x.length/256) ++ low x.length ++ x := rfl
    rw [put,List.append_assoc,List.append_assoc,nat.read]
    simp only [drop_low,size_low,List.take_left,List.drop_left]
  shrinks s := by
    have le := nat.shrinks s
    simp only [List.length_drop]
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans le)
  compute {I u s} h := by
    have a := nat.compute h
    have small := a.second.take (Count.const _ 8)
    have low : Count u (fun i => value (((nat.get (s i)).2).take 8)) :=
      small.fixed 8 (fun _ => List.length_take_le ..)
        (fun i j eq => congrArg (fun x => unary (value x)) eq)
    have n := ((Count.const u 256).mul a.first).add low
    have rest := a.second.drop (Count.const _ 8)
    exact (rest.take n).pair (rest.drop n)

end Uxn.ZK.Proof.Decoding
