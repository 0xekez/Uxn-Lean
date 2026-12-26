import ZKVM.Proof.Universal.PublicData.Step

/-! A stream of the argument packets in the exact order used by
the permutation, including the final bit of every UTF-8 token. -/
namespace Uxn.ZK.Proof.Universal.PublicData
open Compute Compiler Sources Uxn.ZK.Proof.Stream

variable {I : Type} {e : Source I} {u : Env I} {d n : I → Nat}
    {x : I → PublicInput} {args : I → List String}

theorem read (q : Params e u) (num : Count u d)
    (total : Digits u (fun i => d i+2) (fun i => min (2^d i+1) (args i).length))
    (data : Stream.Produces e (fun i => pack (events (args i)) token)) :
    Stream.Produces e (fun i =>
      pack (walk (step (2^d i) (args i).length) (0,0) (events (args i))).2 (key (d i))) := by
  let xs := fun i => events (args i)
  let run := fun i => step (2^d i) (args i).length
  let val := fun i j => reg (d i) (walk.state (run i) (0,0) (xs i) j)
  let row := fun i j => token ((xs i).get j)
  let out := fun i => walk.emit (run i) (0,0) (xs i) (fun p => Compiler.frame (key (d i) p))
  have input : Stream.Produces e (fun i => records (List.ofFn (row i))) := by
    refine data.congr fun i => ?_
    rw [show row i = token ∘ (xs i).get from rfl,← List.map_ofFn,List.ofFn_get]
    simp only [pack,records,List.flatMap_map,xs]
  have size : Small e.toClock (fun i => (xs i).length) val := by
    have width := q.size num.succ.succ.bound
    refine ⟨_,(((Poly.const 2).mul width).add (.const 1)).add width,?_⟩
    intro i j _
    simp only [val,reg,pair_length,digits_length,le_refl]
  have start : Stream.Produces e (fun i => val i 0) := by
    have zero := Digits.zero num.succ.succ
    exact (q.get (zero.pair zero)).congr fun i => by simp [val,walk.state,walk,reg]
  have work : Stream.Produces e (fun i => pair (blocks (out i)) (val i (xs i).length)) := by
    refine Stream.Produces.pass q.data q.scale start input
      (Stream.Produces.rows (xs := xs) (f := fun _ => token) data) size
      ((Poly.const Register.token.width).mono (fun _ => Register.token.short _)) ?_
    intro J a f j access prev byte
    have tick := process (x := fun i => walk.state (run (f i)) (0,0) (xs (f i)) (j i).val)
      (n := fun i => (args (f i)).length) (b := fun i => (xs (f i)).get (j i))
      (num.pull access) (total.pull access) prev byte
    refine tick.congr ?_
    intro i
    simp only [val,walk.next,out,walk.emit,pack,run]
  exact work.first.congr (fun _ => walk.joined ..)

theorem packets_stream (head : Header e n x) :
    Stream.Produces e (fun i => pack (Arguments.table (x i)) (key (x i).logSteps)) := by
  have sizes : Stream.Produces e (fun i => unary (x i).args.length) := by
    have args := Parses.nat.split (x := fun i => (x i).args.length)
      (s := fun i => (x i).args.flatMap arg) head.program.second
    exact natural (n := fun i => (x i).args.length) args.first
  obtain ⟨u,q,num⟩ := head.log.params
  have len := count q (Digits.power num.succ.succ num).succ (fun i => room _) sizes
  obtain ⟨z,r,keys,known⟩ := q.extend len (by
    simp only [digits_length]; exact q.size num.succ.succ.bound)
  exact (read (args := fun i => (x i).args) r (num.pull keys) known head.arguments).congr
    fun i => congrArg (fun xs => pack xs (key (x i).logSteps)) (packets (x i))

end Uxn.ZK.Proof.Universal.PublicData
