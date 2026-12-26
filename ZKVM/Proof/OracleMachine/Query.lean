import ZKVM.Proof.OracleMachine.Bind

/-! A physical oracle query, including construction and clearing of its key. -/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
namespace Query
open Compiler.Routine

private def loadKey := scan (fun b => (put b).toKey)

private theorem loaded (i w x k : Bits) :
    loadKey.Acts ⟨frame x ++ i,k,w⟩ (3*x.length+3) () ⟨i,x.reverse ++ k,w⟩ := by
  induction x generalizing k with
  | nil => exact scan_nil _ _ _ _
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+3 = 2+1+(3*x.length+3) by omega]
    exact scan_bit _ _ _ _ (b := b) (x := x) (put_bit k _ w b).key (ih (b::k))

def ask (z : Option Bool) : Routine Unit := fun π =>
  (loadKey π).seq ((Block.ask z).bind (fun b => push (frame [b]) π))

theorem run {mode : Cost.Access} {z : Option Bool} (ok : mode = .simulation ∨ z = none)
    (key : Bits) (g : Oracle) :
    Sends (.oracle mode) (ask z) key.reverse g (3*key.length+3+(1+4))
      [(g.answer key z).1] (g.answer key z).2 := by
  intro i w r
  have start := loaded i w key.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at start
  let after := advance (3*key.length+3) r
  have q := Block.asked mode ⟨i,key,w⟩ after g ok
  let reply := g.answer key z
  have out := (pushed i [] w (frame [reply.1])).runs mode (advance 1 after) reply.2
  have both := q.bind (q := fun b => (push (frame [b])).run) out
  change Block.Runs _ _ _ _ _ ⟨_,advance 1 after |> advance 4,_⟩ at both
  rw [← advance_add] at both
  rw [advance_add]
  exact (start.runs mode r g).seq both

end Query

variable {I : Type} {e : Source I} {mode : Cost.Access} {key : I → Bits}

theorem Calls.query (g : I → Oracle) {z : Option Bool} (ok : mode = .simulation ∨ z = none)
    (input : Produces e key) :
    Calls e mode g (fun i => [(g i |>.answer (key i) z).1]) (fun i => (g i |>.answer (key i) z).2) := by
  have bound := input.fits
  refine (Calls.pure input.reverse mode g).seq ⟨_,_,?_,fun i => Query.run ok (key i) (g i)⟩
  exact ((Fits.left (Poly.const 3) bound).add (Fits.const 3)).add (Fits.const (1+4))

end Uxn.ZK.Proof.Stream
