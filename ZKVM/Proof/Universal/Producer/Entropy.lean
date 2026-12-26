import ZKVM.Proof.Universal.Producer.Shape

/-! One sampling plan supplies both machines in the exact order used
by Circuit.random. The final random string is used only by the simulator.
Framing and row addresses are literals and consume no coin bits. -/
namespace Uxn.ZK.Proof.Universal.Producer
open Compute Uxn.ZK.Proof.Stream Geometry Proximity Drawing Compiler
open Uxn.ZK.Proof.Additive.Entropy (number)
variable {I : Type} {e : Source I} {u : Env I} {n c h k l s : I → Nat}

namespace Entropy

theorem address {d : Nat} (x : VectorBits d) : Circuit.rowIndex x = number x := by
  have eq : Routing.bits d (Circuit.rowIndex x) = x := by
    funext i
    change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD i.val = x i
    rw [BitVec.getLsbD_ofBoolListLE]
    simp [List.getD,i.isLt]
  exact (Routing.number_bits (Circuit.rowIndex_lt x)).symm.trans (congrArg number eq)

section
variable (n c h k l s : Nat) (r : Coins)

def masks (c h k l s : Nat) :=
  many fun _ : Fin (k+l+s+2) => table h (FieldAt c h).width

def salts (n h : Nat) := many fun _ : Fin 3 => table (h+4) (3*n)

def schedule := tuple (masks c h k l s) (tuple (salts n h)
  (random (Privacy.mixBits n c h (k+l) s)))

def word (c h : Nat) (r : Coins) (j : Nat) (x : Geometry.Row h) :=
  (FieldAt c h).write ((Circuit.sample c h r j).get x)

def data :=
  pair (collected fun j : Fin (k+l+s+2) => Batch.encode (fun x => word c h r j.val x))
    (pair (collected fun j : Fin 3 => Batch.encode ((Circuit.random n c h k l s r).salt j))
      (Privacy.choose n c h k l s r))

theorem mask_order :
    Fills (masks c h k l s) r 0 (Privacy.maskBits c h (k+l) s)
      (collected fun j : Fin (k+l+s+2) => Batch.encode (fun x => word c h r j.val x)) := by
  let f := fun j => j * 2^h * (FieldAt c h).width
  refine Fills.castStart (a := f 0) (Fills.many f ?_) (by simp [f])
  intro i
  simpa only [f,Nat.succ_mul,Nat.add_mul,word,Circuit.sample,Additive.Table.get_build,
    Binary.write,Equiv.symm_apply_apply,address] using!
    Fills.table r (f i.val) h (FieldAt c h).width

theorem salt_order :
    Fills (salts n h) r (Privacy.maskBits c h (k+l) s) (Circuit.tapeLength n c h k l s)
      (collected fun j : Fin 3 => Batch.encode ((Circuit.random n c h k l s r).salt j)) := by
  let f := fun j => Privacy.maskBits c h (k+l) s + j * 2^(h+4) * (3*n)
  refine Fills.castStart (a := f 0) (Fills.many f ?_) (by simp [f])
  intro i
  simpa only [f,Nat.succ_mul,Nat.add_mul,Nat.add_assoc,Circuit.random,Privacy.maskBits,address] using
    Fills.table r (f i.val) (h+4) (3*n)

theorem layout :
    Drawing.read r (schedule n c h k l s) 0 = data n c h k l s r :=
  ((mask_order c h k l s r).pair ((salt_order n c h k l s r).pair
    (Fills.fresh r (Circuit.tapeLength n c h k l s)
      (Privacy.mixBits n c h (k+l) s)))).data

end

theorem maskPlan (p : Shape e u n c h k l s) :
    Generate e (fun i => masks (c i) (h i) (k i) (l i) (s i)) := by
  refine Generate.many (p.params.counter p.banks) _ ?_
  intro J a f j link _ t
  exact t.table_code ((p.params.counter p.height).pull link)
    (p.privateRows.comp f link.scale link.span) ((p.params.counter p.ready.width).pull link)

theorem saltPlan (p : Shape e u n c h k l s) :
    Generate e (fun i => salts (n i) (h i)) := by
  refine Generate.many (p.params.counter (Count.const _ 3)) _ ?_
  intro J a f j link _ t
  exact t.table_code ((p.params.counter p.dim).pull link)
    (p.rows.comp f link.scale link.span) ((p.params.counter p.saltWidth).pull link)

theorem plan (p : Shape e u n c h k l s) :
    Written e (fun i => schedule (n i) (c i) (h i) (k i) (l i) (s i)) :=
  ((maskPlan p).pair ((saltPlan p).pair (Generate.bits (p.params.counter p.challenge)))).written

end Entropy
end Uxn.ZK.Proof.Universal.Producer
