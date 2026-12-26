import ZKVM.Proof.Universal.Wire

/-! Exact meaning of an accepted local query. All translated rows come
from the same three authenticated layers as the current row. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Proximity Geometry Protocol
variable {n c h k l s : Nat} (v : Circuit n c h k l s)

private theorem shifted_rows (f : Binary) (a : Fin s → Bits) :
    atShift f k l s (List.ofFn a) = fun i => join f k l [] (a i) := by
  funext i
  simp [atShift]

variable (base aux proof : Protocol.Entry)

def Shape (_v : Circuit n c h k l s) (base aux proof : Protocol.Entry) : Prop :=
  base.message.commit.extra = scalarExtra n c h ∧
  aux.message.commit.extra = scalarExtra n c h ∧
  proof.message.commit.extra = mixExtra n c h (k+l) s

def Local (i : Point h) (u : Scalar c h) : Prop :=
  let columns := matrix c h k l s base.rows aux.rows proof.rows
  Interleave.mix (mask c h s proof.rows) columns (weight (FieldAt c h) proof.message.reply) i = u ∧
    ∀ j, (v.gates ((FieldAt c h).read base.message.reply)).check
      ((FieldAt c h).read aux.message.reply) columns i j

theorem holds (i : Point h) (u : Scalar c h) :
    v.plan.Holds [proof,aux,base] i u ↔
      v.Shape base aux proof ∧ v.Local base aux proof i u := by
  have opened : (v.ask i).map (Fri.row [proof,aux,base]) =
      base.rows i :: aux.rows i :: proof.rows i ::
      List.ofFn (fun j => aux.rows ((grid c v.slots).shift j i)) := by
    rw [ask,List.map_cons,List.map_cons,List.map_cons,List.map_ofFn]
    rfl
  change v.eval [proof.message,aux.message,base.message] i u ((v.ask i).map (Fri.row [proof,aux,base])) = true ↔ _
  rw [opened]
  simp only [eval,Bool.and_eq_true,beq_iff_eq,evalRow,
    shifted_rows,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const,
    Shape,and_assoc]
  iterate 4 (apply and_congr_right; intro _)
  apply forall_congr'
  intro j
  have same := v.localRight ((FieldAt c h).read base.message.reply) j
    ((grid c v.slots).publicPoint i)
    (join (FieldAt c h) k l (base.rows i) (aux.rows i))
    (unpack (FieldAt c h) k [])
    (unpack (FieldAt c h) k (base.rows ((grid c v.slots).shift j i)))
    (unpack (FieldAt c h) l (aux.rows ((grid c v.slots).shift j i)))
  simp only [Air.check,matrix,full,join]
  unfold join at same
  rw [same]

end Uxn.ZK.Proof.Universal.Circuit
