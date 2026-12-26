import ZKVM.Proof.Universal.ControllerGrid

/-! Local CPU equations commute with every ring homomorphism. This lets
the machine compiler evaluate an entire fixed-width page over a ring
of computable functions, then specialize it at each public input. -/

namespace Uxn.ZK.Proof.Universal.Cpu

variable {R T : Type} [CommRing R] [CommRing T] {n : Nat} (t : T →+* R)

namespace Air

theorem bitChecks_hom (p : Lane T n) :
    (bitChecks p).map t = bitChecks (t ∘ p) := by
  simp [bitChecks,List.map_ofFn,Function.comp_def]

namespace Scan

theorem hom_residuals {step : Fin n → T → T} {next : Fin n → R → R}
    (hs : ∀ i x, t (step i x) = next i (t x)) (initial : T) (w : Lane T n) :
    (residuals initial step w).map t =
      residuals (t initial) next (t ∘ w) := by
  simp only [residuals,List.map_ofFn,Function.comp_def,map_sub,hs,before_map]

end Scan

theorem hom_gate (s : T) (x y : Lane T n) :
    (gate s x y).map t = gate (t s) (t ∘ x) (t ∘ y) := by
  simp [gate,List.map_ofFn,Function.comp_def]

namespace ZeroTest

theorem hom_residuals (x w : Lane T n) :
    (residuals x w).map t = residuals (t ∘ x) (t ∘ w) := by
  unfold residuals
  rw [Scan.hom_residuals (next := fun i z => z * (1 - t (x i))) _ _ _,map_one]
  · rfl
  · intros; simp

end ZeroTest

namespace Add

theorem hom_residuals (x y : Lane T n) (c : T) (w : Lane T n) :
    (residuals x y c w).map t =
      residuals (t ∘ x) (t ∘ y) (t c) (t ∘ w) := by
  apply Scan.hom_residuals
  intro i z
  simp [step]

theorem hom_output (x y : Lane T n) (c : T) (w : Lane T n) :
    t ∘ output x y c w = output (t ∘ x) (t ∘ y) (t c) (t ∘ w) := by
  funext i
  simp only [Function.comp_apply,output,map_add,Scan.before_map t]

end Add

private theorem hom_complement (a : Lane T n) :
    t ∘ complement a = complement (t ∘ a) := by
  funext i
  simp [complement]

namespace Mul

theorem hom_pad (i : Nat) (x : Lane T n) :
    t ∘ pad i x = pad i (t ∘ x) := by
  funext j
  simp [pad,apply_dite t]

theorem hom_checks (i : Fin n) (x : Lane T n)
    (y : T) (acc : Lane T (n+n)) (w : Stage T n) :
    (checks i x y acc w).map t =
      checks i (t ∘ x) (t y) (t ∘ acc) (w.map t) := by
  simp only [checks,List.map_append,List.map_ofFn,Add.hom_residuals,map_zero,hom_pad]
  simp only [Stage.map,Function.comp_def,map_sub,map_mul]

theorem hom_advance (i : Fin n) (acc : Lane T (n+n))
    (w : Stage T n) :
    t ∘ advance i acc w = advance i (t ∘ acc) (w.map t) := by
  rw [advance,Add.hom_output,hom_pad,map_zero]
  rfl

theorem hom_stages (x y : Lane T n) (w : Columns T n) (k : Nat) :
    ((stages x y w k).1.map t,t ∘ (stages x y w k).2) =
    stages (t ∘ x) (t ∘ y) (map t w) k := by
  induction k with
  | zero => simp [stages,Function.comp_def]
  | succ k ih =>
    simp only [stages,← ih]
    split
    · simp only [List.map_append,hom_checks,hom_advance]
      rfl
    · rfl

end Mul

namespace Tree

theorem hom_residuals (root : T) (a : Lane T n)
    (w : Tree T n) :
    (residuals root a w).map t = residuals (t root) (t ∘ a) (map t w) := by
  simp only [residuals,List.map_flatMap,List.map_ofFn,Function.comp_def,map_sub,map_mul,
    map,parent,choose,apply_dite t,apply_ite t,map_one]

end Tree

namespace Shift

theorem hom_residuals (left : Bool) (x : Lane T n)
    (s : Lane T 4) (w : Columns T n) :
    (residuals left x s w).map t =
      residuals left (t ∘ x) (t ∘ s) (w.map t) := by
  have ev (j : Nat) (i : Fin n) : t (wire left j x i) = wire left j (t ∘ x) i := by
    unfold wire
    split <;> split <;> simp
  simp only [residuals,Columns.map,List.map_append,Tree.hom_residuals,map_one,equal,
    List.map_ofFn,Function.comp_def,map_sub,evaluate,map_sum,map_mul,ev,Tree.map]

end Shift

namespace MulDiv

theorem hom_port (s : T) (a b : Lane T 16) (w : Columns T 16) (z : Lane T 32) :
    (port s a b w z).map t =
    port (t s) (t ∘ a) (t ∘ b) (w.map t) (t ∘ z) := by
  have zero : t ∘ (fun _ : Fin 16 => (0 : T)) = fun _ => 0 := by
    funext i
    simp
  have pad (x : Lane T 16) : t ∘ (Mul.pad 0 x : Lane T 32) =
      Mul.pad 0 (t ∘ x) := Mul.hom_pad t 0 x
  simp only [port,Columns.map,List.map_append,List.map_cons,List.map_nil,
    hom_complement,zero,pad,bitChecks_hom,Add.hom_residuals,Add.hom_output,
    ZeroTest.hom_residuals,hom_gate,map_sub,map_mul,map_zero,map_one,Function.comp_apply]

end MulDiv

end Air

open Cpu.Air

theorem hom_bits (x : BitVec n) :
    t ∘ bits T x = bits R x := by
  funext i
  simp [bits,liftBit,apply_ite t]

namespace Alu

theorem hom_result (a b : Lane T 16) (w : Columns T) (k : Kind) :
    t ∘ result a b w k = result (t ∘ a) (t ∘ b) (w.map t) k := by
  have p : t ∘ Air.Mul.output a w.mul.factor w.mul.aux.product =
      Air.Mul.output (t ∘ a) (t ∘ w.mul.factor) (Air.Mul.map t w.mul.aux.product) :=
    congrArg Prod.snd (Air.Mul.hom_stages t a w.mul.factor w.mul.aux.product 16)
  cases k with
  | inc | add | sub =>
    simp only [result,Columns.map,Add.hom_output,hom_bits,hom_complement,map_zero,map_one]
  | mul => exact funext fun i => congrFun p ⟨i.val,by omega⟩
  | and | sft | div => rfl
  | _ =>
    funext i
    simp [result,flag,Columns.map,apply_ite t]

theorem hom_portResult (a b : Lane T 16) (w : Columns T) (z : Lane T 32)
    (k : Kind) : t ∘ portResult a b w z k =
      portResult (t ∘ a) (t ∘ b) (w.map t) (t ∘ z) k := by
  cases k with
  | mul => rfl
  | _ => simp only [portResult,hom_result]

theorem hom_port (div : T) (a b : Lane T 16) (w : Columns T) (z : Lane T 32) :
    (port div a b w z).map t =
      port (t div) (t ∘ a) (t ∘ b) (w.map t) (t ∘ z) := by
  simp only [port,List.map_append,Add.hom_residuals,ZeroTest.hom_residuals,
    Shift.hom_residuals,MulDiv.hom_port,hom_bits,hom_complement,map_zero,map_one,Columns.map]
  simp only [equal,List.map_ofFn,Function.comp_def,map_sub,map_mul,map_add,Shift.Columns.map,
    lo,hi]
  rfl

end Alu

namespace Stack

theorem hom_other (r : Registers T) (w : Columns T) :
    t ∘ other r w = other (r.map t) (w.map t) := by
  funext i
  simp [other,Columns.map,Registers.map]

theorem hom_position (w : Columns T) (i : Fin 13) :
    t ∘ position w i = position (w.map t) i := by
  rw [position,Add.hom_output,hom_bits,map_zero]
  rfl

theorem hom_push (w : Columns T) (p i : Nat) :
    t ∘ push w p i = push (w.map t) p i := by
  funext j
  simp only [push,Function.comp_apply,map_add,map_sub]
  rw [show t (position w (offset p i) j) = _ from congrFun (hom_position t w (offset p i)) j]
  rfl

theorem hom_opposite (r : Registers T) (w : Columns T) (i : Nat) :
    t ∘ opposite r w i = opposite (r.map t) (w.map t) i := by
  rw [opposite,Add.hom_output,hom_bits,hom_other,map_zero]
  rfl

theorem hom_residuals (r : Registers T) (ret keep : T) (w : Columns T) :
    (residuals r ret keep w).map t =
    residuals (r.map t) (t ret) (t keep) (w.map t) := by
  have pos (i : Fin 13) (j : Fin 8) : t (position w i j) = position (w.map t) i j :=
    congrFun (hom_position t w i) j
  simp only [residuals,List.map_append,List.map_flatMap,Add.hom_residuals,hom_bits,
    hom_other,map_zero]
  simp only [equal,List.map_ofFn,Function.comp_def,map_sub,map_mul,mux,map_add,pos]
  rfl

end Stack

namespace Decode

theorem hom_residuals (a : Lane T 8) (w : Columns T) :
    (residuals a w).map t = residuals (t ∘ a) (w.map t) := by
  simp only [residuals,List.map_append,bitChecks_hom,Tree.hom_residuals,map_one]
  rfl

end Decode

namespace Tests

theorem hom_residuals (b : Bytes T) (w : Columns T) :
    (residuals b w).map t =
      residuals (fun i => t ∘ b i) (map t w) := by
  simp only [residuals,List.map_flatMap,ZeroTest.hom_residuals,map,Function.comp_def,
    map_add,bits,liftBit,apply_ite t,map_one,map_zero]

end Tests

namespace Shape

theorem hom_residuals (x : T →+* R) (req : Shape → List T) (w : Shape → T) :
    (residuals req w).map x = residuals (fun t => (req t).map x) (x ∘ w) := by
  simp only [residuals,List.map_cons,map_sub,map_one,map_sum,List.map_flatMap,
    List.map_map,Function.comp_def,map_mul]

end Shape

namespace Select

theorem hom_req (x : T →+* R) (s : T) (u : Decode.Columns T)
    (t : Tests.Columns T) (k : Shape) :
    (req s u t k).map x = req (x s) (u.map x) (Tests.map x t) k := by
  have bit (b : Bool) : x (liftBit b) = liftBit b := by cases b <;> simp [liftBit]
  cases k with
  | deo b a =>
    cases a <;> simp only [req,List.map_append,Tests.deviceReq,List.map_cons,List.map_nil,
      map_sub,map_one,bit] <;> rfl
  | _ =>
    simp only [req,List.map_append,List.map_cons,List.map_nil,map_sub,map_one,map_add,
      bit,apply_ite (List.map x)]
    rfl

theorem hom_residuals (x : T →+* R) (b : Tests.Bytes T) (w : Columns T) :
    (residuals b w).map x =
      residuals (fun i => x ∘ b i) (w.map x) := by
  simp only [residuals,List.map_append,Decode.hom_residuals,Tests.hom_residuals,
    Shape.hom_residuals,hom_req]
  rfl

end Select

namespace Address

open Lanes
variable (pc : Lane T 16) (b : Tests.Bytes T) (w : Columns T)

theorem hom_args (i : Fin 8) :
    (t ∘ (args pc b w i).1,t ∘ (args pc b w i).2) =
      args (t ∘ pc) (fun j => t ∘ b j) (w.map t) i := by
  have h (x y : Lane T 8) : t ∘ (cat x y : Lane T 16) = cat (t ∘ x) (t ∘ y) :=
    map_cat t x y
  fin_cases i <;> simp only [args,Add.hom_output,hom_bits,h,signed,map_zero] <;> try rfl

theorem hom_value (i : Fin 8) :
    t ∘ value pc b w i =
      value (t ∘ pc) (fun j => t ∘ b j) (w.map t) i := by
  simp only [value,Add.hom_output,map_zero,← hom_args]
  rfl

theorem hom_next :
    t ∘ next b w = next (fun j => t ∘ b j) (w.map t) := by
  rw [next,Add.hom_output,hom_bits,map_zero]
  rfl

theorem hom_residuals :
    (residuals pc b w).map t =
      residuals (t ∘ pc) (fun j => t ∘ b j) (w.map t) := by
  simp only [residuals,List.map_append,List.map_flatMap,Add.hom_residuals,
    hom_bits,map_zero,← hom_args]
  rfl

end Address

theorem hom_blend (w v : Shape → T) :
    t (blend w v) = blend (t ∘ w) (t ∘ v) := by
  simp only [blend,map_sum,map_mul,Function.comp_apply]

theorem hom_mix (w : Shape → T) (v : Shape → Lane T n) :
    t ∘ mix w v = mix (t ∘ w) (fun s => t ∘ v s) :=
  funext fun _ => hom_blend _ _ _

theorem hom_equal (x y : Lane T n) :
    (equal x y).map t = equal (t ∘ x) (t ∘ y) := by
  simp only [equal,List.map_ofFn,Function.comp_def,map_sub]

namespace Registers

theorem hom_validate (r : Registers T) :
    r.validate.map t = (r.map t).validate := by
  simp only [validate,map,List.map_append,bitChecks_hom,List.map_cons,List.map_nil,
    map_mul,map_sub,map_one,hom_gate]
  simp [Function.comp_def]

theorem hom_project (w : Shape → T) (v : Shape → Registers T) :
    (project w v).map t = project (t ∘ w) (fun s => (v s).map t) := by
  simp only [project,map,hom_blend,hom_mix]
  rfl

theorem hom_checks (x y : Registers T) :
    (checks x y).map t = checks (x.map t) (y.map t) := by
  simp only [checks,map,List.map_append,List.map_cons,List.map_nil,map_sub,hom_equal]

end Registers

namespace Row

theorem hom_validate (r : Row T) :
    r.validate.map t = (r.map t).validate := by
  simp only [validate,map,Slot.map,List.map_append,Registers.hom_validate,List.map_flatMap,
    Function.comp_def,bitChecks_hom]

end Row

namespace Slot

theorem hom_project (w : Shape → T) (v : Shape → Slot T) :
    (project w v).map t = project (t ∘ w) (fun s => (v s).map t) := by
  simp only [project,map,hom_blend,hom_mix]
  rfl

theorem hom_checks (x y : Slot T) :
    (checks x y).map t = checks (x.map t) (y.map t) := by
  simp only [checks,map,List.map_append,List.map_cons,List.map_nil,map_sub,hom_equal]

end Slot

namespace Retirement

theorem hom_project (w : Shape → T) (v : Shape → Retirement T) :
    (project w v).map t = project (t ∘ w) (fun s => (v s).map t) := by
  simp only [project,map,hom_blend,hom_mix,Registers.hom_project]
  rfl

theorem hom_checks (x y : Retirement T) :
    (checks x y).map t = checks (x.map t) (y.map t) := by
  simp only [checks,map,List.map_append,List.map_cons,List.map_nil,map_sub,hom_equal,Registers.hom_checks]

end Retirement

theorem Row.old_hom (r : Row T) :
    (r.map t).old = fun i => t ∘ r.old i := by
  funext i j
  unfold old
  split <;> simp [map,Slot.map]

namespace Aux

open Lanes

theorem hom_operand (b : Tests.Bytes T) (x : Plan.W) :
    t ∘ operand b x = operand (fun j => t ∘ b j) x := by
  cases x with
  | little => exact map_cat _ _ _
  | byte =>
    unfold operand extended
    rw [map_cat]
    simp [Function.comp_def]
  | _ => funext i; simp [operand]

theorem hom_cleared (w : Aux T) :
    w.cleared.map t = (w.map t).cleared := by
  have h : Air.Mul.map t (fun _ : Fin 16 => ⟨fun _ => 0,fun _ => 0⟩) =
      fun _ => ⟨fun _ => 0,fun _ => 0⟩ := by
    funext i
    simp [Air.Mul.map,Air.Mul.Stage.map,Function.comp_def]
  simp only [cleared,setProduct,map,Alu.Columns.map,MulDiv.Columns.map,h]

theorem hom_port (r : Registers T) (b : Tests.Bytes T) (w : Aux T) (z : Lane T 32) :
    (port r b w z).map t =
      port (r.map t) (fun i => t ∘ b i) (w.map t) (t ∘ z) := by
  simp only [port,List.map_append,Select.hom_residuals,Stack.hom_residuals,
    Address.hom_residuals,hom_equal,hom_mix,hom_operand,Alu.hom_port,Select.division,map_add]
  rfl

end Aux

private theorem hom_mux (s : T) (x y : Lane T 8) :
    t ∘ Stack.mux s x y = Stack.mux (t s) (t ∘ x) (t ∘ y) := by
  funext i
  simp only [Stack.mux,Function.comp_apply,map_add,map_mul,map_sub]

theorem hom_orient (s : T) (p : Retirement T) :
    (orient s p).map t = orient (t s) (p.map t) := by
  simp only [orient,Retirement.map,Registers.map,hom_mux]

namespace Wires

open Lanes Cpu.Plan
variable (q : Wires T)

private theorem hom_extended (x : Lane T 8) :
    t ∘ extended x = extended (t ∘ x) := by
  unfold extended
  rw [map_cat]
  simp [Function.comp_def]

private theorem hom_ram (x : Lane T 16) :
    t ∘ ram x = ram (t ∘ x) := by
  unfold ram
  rw [map_cat]
  simp [Function.comp_def]

private theorem hom_bank (s : T) (x : Lane T 8) :
    t ∘ bank s x = bank (t s) (t ∘ x) := by
  unfold bank
  rw [map_cat]
  congr 1
  funext i
  simp only [Function.comp_apply,apply_ite t]
  split
  · rfl
  · exact congrFun (hom_bits t 256#9) i

theorem hom_word (x : W) :
    t ∘ q.word x = (q.map t).word x := by
  cases x with
  | pc | vector | name | length => rfl
  | zero => funext i; simp [word]
  | byte => exact hom_extended t _
  | little | pair => exact map_cat _ _ _
  | alu => exact Alu.hom_portResult _ _ _ _ _ _
  | zeroNext => rw [word,hom_extended,Address.hom_next]; rfl
  | _ => rw [word,Address.hom_value]; rfl

theorem hom_byte (x : B) :
    t ∘ q.byte x = (q.map t).byte x := by
  cases x with
  | old => rfl
  | high w => exact congrArg high (hom_word t q w)
  | low w => exact congrArg low (hom_word t q w)
  | constant => exact hom_bits _ _
  | nextPort => exact Address.hom_next _ _ _

theorem hom_address (p : Plan) (x : Plan.Address) :
    t ∘ q.address p x = (q.map t).address p x := by
  cases x with
  | ram => rw [address,hom_ram,hom_word]; rfl
  | port => rw [address,port,map_cat,hom_bits,hom_byte]; rfl
  | pop => rw [address,hom_bank,Stack.pop,Stack.hom_position]; rfl
  | push => rw [address,hom_bank,Stack.hom_push]; rfl
  | other => rw [address,hom_bank,map_sub,map_one,Stack.hom_opposite]; rfl

theorem hom_events (p : Plan) (xs : List Call) (i : Nat) :
    (q.events p xs i).map (Slot.map t) = (q.map t).events p xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | read => rw [events,List.map_cons,ih,Slot.map,map_one,hom_address]; rfl
    | write => rw [events,List.map_cons,ih,Slot.map,map_one,hom_address,hom_byte]; rfl

theorem hom_fetch : q.fetch.map t = (q.map t).fetch := by
  rw [fetch,Slot.map,map_one,hom_ram]
  rfl

theorem hom_slots (p : Plan) (i : Fin 13) :
    (q.slots p i).map t = (q.map t).slots p i := by
  have g : (q.fetch :: q.events p p.calls 1).map (Slot.map t) =
      (q.map t).fetch :: (q.map t).events p p.calls 1 := by
    rw [List.map_cons,hom_fetch,hom_events]
  rw [slots,slots,← g,List.getElem?_map]
  cases (q.fetch :: q.events p p.calls 1)[i.val]? <;> simp [Slot.encode,Slot.map,Function.comp_def]

theorem hom_state (p : Plan) : (q.state p).map t = (q.map t).state p := by
  simp only [state,Registers.map,hom_word,Stack.hom_push,Stack.hom_opposite,
    apply_ite t,map_one]
  cases p.setName <;> simp only [Bool.false_eq_true,if_false,if_true,hom_word] <;> rfl

theorem hom_after (p : Plan) : (q.after p).map t = (q.map t).after p := by
  unfold after
  cases p.out <;>
    simp only [Retirement.map,hom_state,liftBit,apply_ite t,map_one,map_zero,hom_byte]
  simp [Function.comp_def]

theorem hom_packet (i : Fin 13) :
    (q.packet i).map t = (q.map t).packet i := by
  simp only [packet,Slot.hom_project,hom_slots]
  rfl

theorem hom_result : q.result.map t = (q.map t).result := by
  simp only [result,Retirement.hom_project,hom_after]
  rfl

theorem hom_outputs (x : Row T) :
    (q.outputs x).map t = (q.map t).outputs (x.map t) := by
  simp only [outputs,List.map_append,List.map_flatMap,Slot.hom_checks,hom_packet,
    Retirement.hom_checks,hom_orient,hom_result]
  rfl

end Wires

namespace Body

theorem hom_port (p : Body T) (z : Lane T 32) :
    (p.portResiduals z).map t = (p.map t).portResiduals (t ∘ z) := by
  simp only [portResiduals,List.map_append,Row.hom_validate,Aux.hom_port,Wires.hom_outputs,
    map,portWires,Row.old_hom,Wires.map,Aux.hom_cleared]
  rfl

end Body

namespace SlotRouter

namespace Signals

theorem hom_validate (s : Signals T) :
    s.validate.map t = (s.map t).validate := by
  simp only [validate,checked,flags,map,List.map_append,List.map_cons,List.map_nil,
    map_mul,map_sub,map_one,hom_gate,bitChecks_hom]
  simp [Function.comp_def]

end Signals

theorem hom_first (s : Signals T) : (first s).map t = first (s.map t) := by
  simp [first,Slot.map,Signals.map,Function.comp_def,addr,apply_ite t]

theorem hom_second (s : Signals T) : (second s).map t = second (s.map t) := by
  simp [second,Slot.map,Signals.map,Function.comp_def,addr,apply_ite t]
  rfl

theorem hom_combine (s : Signals T) (u : Lane T 34) (lo hi : T) :
    t ∘ combine s u lo hi = combine (s.map t) (t ∘ u) (t lo) (t hi) := by
  funext i
  simp only [combine,← hom_first,← hom_second,slot_map,Function.comp_apply,map_mul,map_add]
  rfl

end SlotRouter

end Uxn.ZK.Proof.Universal.Cpu
