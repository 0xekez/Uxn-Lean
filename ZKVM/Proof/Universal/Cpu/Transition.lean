import ZKVM.Proof.Universal.Cpu.Project
import ZKVM.Proof.Universal.Cpu.Validate

/-! The full local transition check. Soundness extracts an actual
transaction on the sparse bus, including exact ordering of all reads,
writes and console output. No consistency across rows is assumed. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Proximity

variable {R : Type}

namespace Wires

def packet [CommRing R] (q : Wires R) (i : Fin 13) :=
  Slot.project q.aux.select.enabled (fun s => q.slots (Plan.build s) i)

def result [CommRing R] (q : Wires R) :=
  Retirement.project q.aux.select.enabled (fun s => q.after (Plan.build s))

def outputs [CommRing R] (q : Wires R) (x : Row R) :=
  (List.finRange 13).flatMap (fun i => Slot.checks (x.slots i) (q.packet i)) ++
  Retirement.checks (orient q.ret x.final) q.result

variable (f : Binary) (r : Regs) (b : Window)

theorem packet_honest (i : Fin 13) : (honest f r b).packet i =
    Slot.encode f.K ((inputs r b).transaction (chosen b)).1[i.val]? := by
  have he : (honest f r b).aux.select.enabled = Shape.single f.K (tag b) := rfl
  rw [packet,he,Slot.project_single]
  exact slots_honest f r b i

theorem result_honest : (honest f r b).result =
    orient (liftBit (inputs r b).ret)
    (Retirement.encode f.K ((inputs r b).transaction (chosen b)).2) := by
  have he : (honest f r b).aux.select.enabled = Shape.single f.K (tag b) := rfl
  rw [result,he,Retirement.project_single]
  exact after_honest f r b

theorem outputs_iff (x : Row f.K) (hr : x.initial = Registers.encode f.K r) :
    Vanish ((honest f r b).outputs x) ↔
    x = Row.encode f.K r ((inputs r b).transaction (chosen b)).1
      ((inputs r b).transaction (chosen b)).2 := by
  have he : (honest f r b).ret = liftBit (inputs r b).ret := rfl
  have ha : ∀ g : Fin 13 → List f.K,
      Vanish ((List.finRange 13).flatMap g) ↔ ∀ i, Vanish (g i) := by
    intro g
    simp only [Vanish,List.forall_mem_flatMap,List.mem_finRange,forall_const]
  obtain ⟨u,v,w⟩ := x
  change u = _ at hr
  subst u
  simp only [outputs,vanish_append,ha,Slot.checks_iff,packet_honest,
    Retirement.checks_iff,result_honest,he,(orient_injective _).eq_iff,
    Row.encode,Row.mk.injEq,true_and]
  exact and_congr (funext_iff.symm) Iff.rfl

end Wires

namespace Body

def portWires [Zero R] (p : Body R) (z : Lane R 32) : Wires R :=
  ⟨p.row.initial,p.row.old,p.aux.cleared,z⟩

def wires [CommRing R] (p : Body R) : Wires R := p.portWires p.aux.product

def residuals [CommRing R] (p : Body R) : List R :=
  p.row.validate ++ Aux.residuals p.row.initial p.row.old p.aux ++ p.wires.outputs p.row

def honest (f : Binary) (r : Regs) (xs : List Access) (t : Retire) : Body f.K :=
  ⟨Row.encode f.K r xs t,Aux.honest f r (window xs)⟩

theorem sound (f : Binary) (p : Body f.K) (h : Vanish p.residuals) :
    ∃ r xs t, p.row = Row.encode f.K r xs t ∧ Bus.Matches (cpu r) xs t ∧
      xs.length ≤ 13 ∧ t.writes.length ≤ 1 := by
  rw [residuals,vanish_append,vanish_append,Row.validate_iff] at h
  obtain ⟨⟨⟨⟨r,hr⟩,b,hb⟩,ha⟩,ho⟩ := h
  rw [hr,hb,Aux.correct] at ha
  have hw : p.wires = Wires.honest f r b := by
    rw [wires,portWires,hr,hb,ha]
    rfl
  rw [hw,Wires.outputs_iff f r b _ hr] at ho
  refine ⟨_,_,_,ho,?_,Input.bounds (inputs r b) (Wires.tag b)⟩
  rw [transaction_correct]
  exact follow_matches _ _ _

theorem matches_bounds (r : Regs) (xs : List Access) (t : Retire)
    (h : Bus.Matches (cpu r) xs t) : xs.length ≤ 13 ∧ t.writes.length ≤ 1 := by
  have h' := (inputs r (window xs)).bounds (Wires.tag (window xs))
  unfold Wires.tag at h'
  rw [transaction_iff] at h
  unfold chosen at h
  rw [h] at h'
  exact h'

theorem complete (f : Binary) (r : Regs) (xs : List Access) (t : Retire)
    (h : Bus.Matches (cpu r) xs t) : Vanish (honest f r xs t).residuals := by
  have hb : (honest f r xs t).row.old = Tests.lift f.K (window xs) :=
    old_encode r xs t (matches_bounds r xs t h).1
  have hr : (honest f r xs t).row.initial = Registers.encode f.K r := rfl
  have hw : (honest f r xs t).wires = Wires.honest f r (window xs) := by
    rw [wires,portWires,hr,hb]
    rfl
  rw [residuals,vanish_append,vanish_append,Row.validate_iff,hw,Wires.outputs_iff _ _ _ _ hr,
    hr,hb,Aux.correct,(transaction_iff _ _ _).mp h]
  exact ⟨⟨⟨⟨r,rfl⟩,window xs,rfl⟩,rfl⟩,rfl⟩

private def zeroRegs : Regs := ⟨0,0,0,0,none,0⟩

/-- A legal BRK transaction used in disabled rows. -/
def dummy (f : Binary) : Body f.K :=
  honest f zeroRegs [⟨.ram 0,0,0⟩] ⟨{zeroRegs with pc := 1},true,[]⟩

theorem dummy_valid (f : Binary) : Vanish (dummy f).residuals := by
  unfold dummy
  exact complete f _ _ _ (.read .done)

end Body
end Uxn.ZK.Proof.Universal.Cpu
