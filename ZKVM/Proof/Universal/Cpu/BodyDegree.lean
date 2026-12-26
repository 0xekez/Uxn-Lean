import ZKVM.Proof.Universal.Cpu.Body

namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial Lanes
variable {R : Type} {d : Nat}

structure Slot.Small [CommRing R] (d : Nat) (s : Slot R[X]) : Prop where
  active : s.active.natDegree ≤ d
  addr : Bounded d s.addr
  old : Bounded d s.old
  new : Bounded d s.new

structure Retirement.Small [CommRing R] (d : Nat) (s : Retirement R[X]) : Prop where
  state : s.state.Small d
  brk : s.brk.natDegree ≤ d
  stdout : s.stdout.natDegree ≤ d
  stderr : s.stderr.natDegree ≤ d
  value : Bounded d s.value

structure Row.Small [CommRing R] (d : Nat) (r : Row R[X]) : Prop where
  initial : r.initial.Small d
  slots : ∀ i, (r.slots i).Small d
  final : r.final.Small d

structure Aux.Small [CommRing R] (d : Nat) (w : Aux R[X]) : Prop where
  select : Select.Small d w.select
  stack : Stack.Small d w.stack
  address : Address.Small d w.address
  a : Bounded d w.a
  b : Bounded d w.b
  alu : Alu.Small d w.alu

theorem Row.old_degree [CommRing R] {r : Row R[X]} (hr : r.Small d)
    (i : Nat) : Bounded d (r.old i) := by
  intro j
  unfold old
  split
  · exact (hr.slots _).old _
  · simp

theorem Row.old_eval [CommRing R] (t : R) (r : Row R[X]) :
    (r.map (eval t)).old = fun i => eval t ∘ r.old i := by
  funext i j
  unfold old
  split <;> simp [map,Slot.map]

theorem Row.layout_small [CommRing R] {p : Lane R[X] 615} (h : Bounded d p) :
    Small d (layout p) := by
  constructor
  · constructor <;> first | exact h _ | exact fun _ => h _
  · intro i
    constructor <;> first | exact h _ | exact fun _ => h _
  · constructor
    · constructor <;> first | exact h _ | exact fun _ => h _
    all_goals first | exact h _ | exact fun _ => h _

namespace Aux

theorem operand_degree [CommRing R] {b : Tests.Bytes R[X]} (hb : ∀ i, Bounded d (b i))
    (x : Plan.W) : Bounded d (operand b x) := by
  cases x with
  | little => exact cat_degree (hb _) (hb _)
  | byte => exact cat_degree (x := fun _ : Fin 8 => (0:R[X])) (by intro i; simp) (hb _)
  | _ => intro i; simp [operand]

theorem eval_operand [CommRing R] (t : R) (b : Tests.Bytes R[X]) (x : Plan.W) :
    eval t ∘ operand b x = operand (fun j => eval t ∘ b j) x := by
  cases x with
  | little => exact map_cat _ _ _
  | byte =>
    unfold operand extended
    rw [map_cat]
    simp [Function.comp_def]
  | _ => funext i; simp [operand]

end Aux

end Uxn.ZK.Proof.Universal.Cpu
