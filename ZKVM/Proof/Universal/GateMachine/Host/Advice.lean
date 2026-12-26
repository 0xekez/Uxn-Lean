import ZKVM.Proof.Universal.GateMachine.Host.Values

/-! Recover the two variable-length carry lanes followed by the
four zero-test lanes from the contiguous host advice block. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller

variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}

structure AdviceData (u : Env I) (f : I → Binary) {d : I → Nat}
    (a : (i : I) → Controller.Advice (f i).K (d i)) : Prop where
  index : Vec u f (fun i => (a i).index)
  offset : Vec u f (fun i => (a i).offset)
  vector : Vec u f (fun i => (a i).vector)
  newVector : Vec u f (fun i => (a i).newVector)
  status : Vec u f (fun i => (a i).status)
  payload : Vec u f (fun i => (a i).payload)

theorem advice (w : Width u f) (num : Count u d)
    {r : (i : I) → Fin (2*d i+48) → (f i).K} (data : Vec u f r) :
    AdviceData u f (fun i => Controller.Advice.layout (r i)) where
  index := Vec.pick data w num (fun i => (Advice.layout (d := d i) id).index)
    (.const _ 0) (fun _ _ => (Nat.zero_add _).symm)
  offset := Vec.pick data w num (fun i => (Advice.layout (d := d i) id).offset)
    num (fun _ _ => rfl)
  vector := Vec.pick data w (.const _ 16) (fun i => (Advice.layout (d := d i) id).vector)
    (num.add num) (fun _ _ => rfl)
  newVector := Vec.pick data w (.const _ 16) (fun i => (Advice.layout (d := d i) id).newVector)
    ((num.add num).add (.const _ 16)) (fun _ _ => (Nat.add_assoc _ _ _).symm)
  status := Vec.pick data w (.const _ 8) (fun i => (Advice.layout (d := d i) id).status)
    ((num.add num).add (.const _ 32)) (by
      intro i j
      change d i+d i+(16+(16+j.val)) = _
      omega)
  payload := Vec.pick data w (.const _ 8) (fun i => (Advice.layout (d := d i) id).payload)
    ((num.add num).add (.const _ 40)) (by
      intro i j
      change d i+d i+(16+(16+(8+j.val))) = _
      omega)

end Uxn.ZK.Proof.Universal.GateMachine.Host
