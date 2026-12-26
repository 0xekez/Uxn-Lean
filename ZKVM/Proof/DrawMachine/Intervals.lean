import ZKVM.Proof.Board.Grid
import ZKVM.Proof.DrawMachine.Program

/-!
Each row consumes a fixed-width interval, independent of its address.
Mask tables have equal sizes. Salt tables double at each level.
-/
namespace Uxn.ZK.Proof.Drawing
open Compiler Uxn.ZK.Proof.Stream Proximity

def table (d w : Nat) : Plan :=
  (Batch.order d).flatMap fun x => protect (tuple (literal (List.ofFn x)) (random w))

def many {n : Nat} (v : Fin n → Plan) := (List.finRange n).flatMap fun i => protect (v i)

def collected {n : Nat} (x : Fin n → Bits) := pack (List.finRange n) x

theorem select {I : Type} {e : Source I} {n : I → Nat}
    {v : (i : I) → Fin (n i) → Bits}
    (a : Stream.Produces e (fun i => collected (v i)))
    (j : (i : I) → Fin (n i)) (idx : Counter e (fun i => (j i).val)) :
    Stream.Produces e (fun i => v i (j i)) := by
  have h := Stream.Produces.get (enc := v) (xs := fun i => List.finRange (n i)) a
    (fun i => ⟨(j i).val,by simp⟩) idx
  exact h.congr (fun i => by simp)

namespace Fills
variable {r : Coins} {n : Nat}

theorem rows {v : Fin n → Plan} {x : Fin n → Bits} (offset : Nat → Nat)
    (parts : ∀ i, Fills (v i) r (offset i.val) (offset (i.val+1)) (x i)) :
    Fills (List.ofFn v).flatten r (offset 0) (offset n) (List.ofFn x).flatten := by
  induction n generalizing offset with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons]
    exact (parts 0).append (ih (fun j => offset (j+1)) (fun i => parts i.succ))

theorem many {v : Fin n → Plan} {x : Fin n → Bits} (offset : Nat → Nat)
    (parts : ∀ i, Fills (v i) r (offset i.val) (offset (i.val+1)) (x i)) :
    Fills (Drawing.many v) r (offset 0) (offset n) (collected x) := by
  have ok := rows (v := fun i => protect (v i)) (x := fun i => frame (x i)) offset
    (fun i => (parts i).framed)
  simpa only [Drawing.many,collected,pack,List.ofFn_eq_map,List.flatMap_def] using ok

theorem castStart {p : Plan} {a b c : Nat} {x : Bits} (h : Fills p r a b x)
    (eq : a = c) : Fills p r c b x := eq ▸ h

theorem table (r : Coins) (a d w : Nat) :
    Fills (Drawing.table d w) r a (a+2^d*w)
      (Batch.encode (fun x : VectorBits d =>
        List.ofFn fun j : Fin w => r (a+Additive.Entropy.number x*w+j.val))) := by
  simp only [Drawing.table,Batch.encode,pack,Batch.order,List.flatMap_def,List.map_ofFn,
    Function.comp_def,Batch.record]
  let offset := fun i => a+i*w
  rw [show a+2^d*w = offset (2^d) from rfl]
  have zero : offset 0 = a := by simp [offset]
  refine (show Fills _ _ (offset 0) (offset (2^d)) _ from rows offset ?_) |>.castStart zero
  intro i
  rw [Routing.number_bits i.isLt]
  have step := (fixed r (offset i.val) (List.ofFn (Routing.bits d i.val))).pair
    (fresh r (offset i.val) w)
  simpa only [offset,Nat.succ_mul,← Nat.add_assoc] using step.framed

end Fills
end Uxn.ZK.Proof.Drawing
