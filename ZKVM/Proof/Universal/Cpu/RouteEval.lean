import ZKVM.Proof.Universal.Cpu.Projected

namespace Uxn.ZK.Proof.Universal.Cpu.Wires
open Air Lanes Polynomial Plan
variable {R : Type} [CommRing R] (t : R) (q : Wires R[X])

private theorem eval_extended (x : Lane R[X] 8) :
    eval t ∘ extended x = extended (eval t ∘ x) := by
  unfold extended
  rw [map_cat]
  simp [Function.comp_def]

private theorem eval_ram (x : Lane R[X] 16) :
    eval t ∘ ram x = ram (eval t ∘ x) := by
  unfold ram
  rw [map_cat]
  simp [Function.comp_def]

private theorem eval_bank (s : R[X]) (x : Lane R[X] 8) :
    eval t ∘ bank s x = bank (eval t s) (eval t ∘ x) := by
  unfold bank
  rw [map_cat]
  congr 1
  funext i
  simp only [Function.comp_apply,apply_ite (eval t)]
  split
  · rfl
  · exact congrFun (eval_bits t 256#9) i

theorem eval_word (x : W) :
    eval t ∘ q.word x = (q.map (eval t)).word x := by
  cases x with
  | pc | vector | name | length => rfl
  | zero => funext i; simp [word]
  | byte => exact eval_extended t _
  | little | pair => exact map_cat _ _ _
  | alu => exact Alu.eval_portResult _ _ _ _ _ _
  | zeroNext => rw [word,eval_extended,Address.eval_next]; rfl
  | _ => rw [word,Address.eval_value]; rfl

theorem eval_byte (x : B) :
    eval t ∘ q.byte x = (q.map (eval t)).byte x := by
  cases x with
  | old => rfl
  | high w => exact congrArg high (eval_word t q w)
  | low w => exact congrArg low (eval_word t q w)
  | constant => exact eval_bits _ _
  | nextPort => exact Address.eval_next _ _ _

theorem eval_address (p : Plan) (x : Plan.Address) :
    eval t ∘ q.address p x = (q.map (eval t)).address p x := by
  cases x with
  | ram => rw [address,eval_ram,eval_word]; rfl
  | port => rw [address,port,map_cat,eval_bits,eval_byte]; rfl
  | pop => rw [address,eval_bank,Stack.pop,Stack.eval_position]; rfl
  | push => rw [address,eval_bank,Stack.eval_push]; rfl
  | other => rw [address,eval_bank,eval_sub,eval_one,Stack.eval_opposite]; rfl

theorem eval_events (p : Plan) (xs : List Call) (i : Nat) :
    (q.events p xs i).map (Slot.map (eval t)) = (q.map (eval t)).events p xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | read => rw [events,List.map_cons,ih,Slot.map,eval_one,eval_address]; rfl
    | write => rw [events,List.map_cons,ih,Slot.map,eval_one,eval_address,eval_byte]; rfl

theorem eval_fetch : q.fetch.map (eval t) = (q.map (eval t)).fetch := by
  rw [fetch,Slot.map,eval_one,eval_ram]
  rfl

theorem eval_slots (p : Plan) (i : Fin 13) :
    (q.slots p i).map (eval t) = (q.map (eval t)).slots p i := by
  have g : (q.fetch :: q.events p p.calls 1).map (Slot.map (eval t)) =
      (q.map (eval t)).fetch :: (q.map (eval t)).events p p.calls 1 := by
    rw [List.map_cons,eval_fetch,eval_events]
  rw [slots,slots,← g,List.getElem?_map]
  cases (q.fetch :: q.events p p.calls 1)[i.val]? <;> simp [Slot.encode,Slot.map,Function.comp_def]

theorem eval_state (p : Plan) : (q.state p).map (eval t) = (q.map (eval t)).state p := by
  simp only [state,Registers.map,eval_word,Stack.eval_push,Stack.eval_opposite,
    apply_ite (eval t),eval_one]
  cases p.setName <;> simp only [Bool.false_eq_true,if_false,if_true,eval_word] <;> rfl

theorem eval_after (p : Plan) : (q.after p).map (eval t) = (q.map (eval t)).after p := by
  unfold after
  cases p.out <;>
    simp only [Retirement.map,eval_state,liftBit,apply_ite (eval t),eval_one,eval_zero,eval_byte]
  simp [Function.comp_def]

end Uxn.ZK.Proof.Universal.Cpu.Wires
