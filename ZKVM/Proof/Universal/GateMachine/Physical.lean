import ZKVM.Proof.Universal.GateMachine.Peripherals

/-! Reuse a row's physical projections across all six subrelations. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Arithmetic Proximity AdjacentAir
open AdjacentAir.Peripherals (width coreWire memWire argWire memAux argAux writeAux)
open Producer.Peripherals (attach)
variable {I : Type} {u : Env I} {k h : I → Nat} {f : I → Binary}

private theorem extend_eq {R : Type} {k l m n : Nat} (r : Fin (k+l) → R)
    (a : Fin m → Fin k) (b : Fin n → Fin l) :
    Fin.append ((r ∘ Fin.castAdd l) ∘ a) ((r ∘ Fin.natAdd k) ∘ b) =
      r ∘ Peripherals.extend a b := by
  funext i
  cases i using Fin.addCases <;> simp [Peripherals.extend]

theorem widthCount (height : Count u h) (cols : Count u k) :
    Count u (fun i => width (h i) (k i)) :=
  ((cols.add (.const _ 179)).add ((Count.const _ 4).mul height)).congr
    (fun _ => congrArg unary (Peripherals.width_eq ..).symm)

theorem coreCount (height : Count u h) (cols : Count u (fun i => width (h i) (k i))) :
    Count u k :=
  ((cols.sub ((Count.const _ 4).mul height)).sub (.const _ 179)).congr
    (fun _ => by simp [Peripherals.width_eq])

variable {r : (i : I) → Fin (width (h i) (k i)+8) → (f i).K}

theorem coreData (w : Width u f) (height : Count u h) (cols : Count u k) (data : Vec u f r) :
    Vec u f (fun i => r i ∘ (Fin.castAdd 8 ∘ coreWire (h i) (k i))) :=
  Vec.left (Vec.left data w (widthCount height cols)) w cols

theorem memoryData (w : Width u f) (height : Count u h) (cols : Count u k) (data : Vec u f r) :
    Vec u f (fun i => r i ∘ Peripherals.extend (memWire (h i) (k i)) memAux) := by
  have num := widthCount height cols
  have body := Vec.right (Vec.left data w num) w cols
  have aux := Vec.right data w num
  have mem := memWidth height
  have hi := Vec.left (m := fun _ => 4) (n := fun _ => 4) aux w (.const _ 4)
  exact (attach (Vec.left body w mem) hi).eq fun i =>
    congrArg List.ofFn (extend_eq (r i) (memWire _ _) memAux)

theorem argData (w : Width u f) (height : Count u h) (cols : Count u k) (data : Vec u f r) :
    Vec u f (fun i => r i ∘ Peripherals.extend (argWire (h i) (k i)) argAux) := by
  have num := widthCount height cols
  have body := Vec.right (Vec.left data w num) w cols
  have aux := Vec.right (m := fun _ => 4) (n := fun _ => 4) (Vec.right data w num) w (.const _ 4)
  have hi := Vec.left (m := fun _ => 2) (n := fun _ => 2) aux w (.const _ 2)
  have mem := memWidth height
  exact (attach (Vec.right body w mem) hi).eq fun i =>
    congrArg List.ofFn (extend_eq (r i) (argWire _ _) argAux)

theorem writeData (w : Width u f) (height : Count u h) (cols : Count u k) (data : Vec u f r) :
    Vec u f (fun i => r i ∘ Peripherals.extend (coreWire (h i) (k i)) writeAux) := by
  have num := widthCount height cols
  have aux := Vec.right (m := fun _ => 4) (n := fun _ => 4) (Vec.right data w num) w (.const _ 4)
  have hi := Vec.right (m := fun _ => 2) (n := fun _ => 2) aux w (.const _ 2)
  exact (attach (coreData w height cols data) hi).eq fun i =>
    congrArg List.ofFn (extend_eq (r i) (coreWire _ _) writeAux)

end Uxn.ZK.Proof.Universal.GateMachine
