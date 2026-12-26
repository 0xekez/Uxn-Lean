import ZKVM.Proof.Universal.AdjacentAir.Adapter

/-!
At each private point the clock equals its public row number. Extract
one coordinate by moving it to the first position in the cube basis and
using the one-bit selector. This needs no committed clock or row counter.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Padding
open Cpu.Air Proximity Geometry Adjacent Polynomial Constraint MemoryAir
variable {f : Binary} {c h k : Nat}

private def swap (i : Fin h) : Equiv.Perm (Fin h) :=
  Equiv.swap i ⟨0,Nat.zero_lt_of_lt i.isLt⟩

private def reorder (s : Cube f h) (i : Fin h) : Cube f h where
  point a := s.point (a ∘ swap i)
  inj := by
    intro a b eq
    funext j
    simpa using congrFun (s.inj eq) ((swap i).symm j)
  add a b := s.add (a ∘ swap i) (b ∘ swap i)

private def coordinates (c h : Nat) : Cube (FieldAt c h) h := subspace c 0 (h+1)

def clock (c h : Nat) (x : Scalar c h) : Lane (Scalar c h) h := fun i =>
  prefixValue (reorder (coordinates c h) i) (outside c 0 (h+1)) 1 (fun _ => true) x

theorem clock_private (c : Nat) (a : VectorBits h) (i : Fin h) :
    clock c h ((grid c (slots h)).privatePoint a) i = liftBit (a i) := by
  let s := coordinates c h
  let y := a ∘ (swap i).symm
  have pt : (grid c (slots h)).privatePoint a =
      (reorder s i).point y + outside c 0 (h+1) := by
    change s.point a + _ = s.point (y ∘ swap i) + _
    have same : y ∘ swap i = a := by funext j; simp [y]
    rw [same]
  have matchBit : Match 1 (fun _ => true) y ↔ a i = true := by
    let j : Fin h := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have base : y j = a i := by simp [y,j,swap]
    constructor
    · intro ok
      exact base.symm.trans (ok j (by simp [j]))
    · intro one k lt
      have eq : k = j := Fin.ext (by change k.val = 0; omega)
      exact eq.symm ▸ base.trans one
  rw [clock,pt,prefix_point]
  simp only [matchBit,liftBit]

theorem clock_row (c : Nat) (n : Fin (2^h)) :
    clock c h (point c h n) = bits (Scalar c h) (BitVec.ofNat h n.val) := by
  funext i
  simp only [point,bits,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,
    Bool.true_and]
  exact clock_private (h := h) c (row h n) i

theorem clock_poly (c h : Nat) :
    ∃ t : Lane (Scalar c h)[X] h, Bounded (budget h) t ∧ ∀ x, clock c h x = eval x ∘ t := by
  have per (i : Fin h) : ∃ p : (Scalar c h)[X], p.natDegree < 2^h ∧
      ∀ x, clock c h x i = p.eval x :=
    prefix_poly (reorder (coordinates c h) i) (outside c 0 (h+1)) 1 (fun _ => true)
  choose p deg ev using per
  exact ⟨p,fun i => by have := deg i; unfold budget; omega,fun x => funext fun i => ev i x⟩

structure Adapter (k h : Nat) where
  slot : Cpu.Slot (Fin k)
  padding : Lane (Fin k) 8
  packet : Packet (Fin k) h

namespace Adapter
variable (a : Adapter k h)

private def plans (c h : Nat) := Vector.ofFn fun i : Fin h =>
  let u := reorder (coordinates c h) i
  (PrefixPlan.prepare u 1, u.point (fun _ => true) + outside c 0 (h+1))

private theorem plans_eq (c h : Nat) (x : Scalar c h) (i : Fin h) :
    (plans c h)[i.val].1.run 1 (x - (plans c h)[i.val].2) = clock c h x i := by
  simp only [plans,Vector.getElem_ofFn]
  exact PrefixPlan.run_eq (reorder (coordinates c h) i) _ _ _ le_rfl _ _

private abbrev packedRun (c : Nat) :=
  (fun (x : Scalar c h) (r : Lane (Scalar c h) k) =>
    residuals (a.slot.map r) (r ∘ a.padding) (clock c h x) (a.packet.map r), ())

@[noinline] private def fastRun (c : Nat) :
    (Scalar c h → Lane (Scalar c h) k → List (Scalar c h)) × Unit :=
  let table := plans c h
  (fun x r =>
    let time := fun (i : Fin h) => table[i.val].1.run 1 (x - table[i.val].2)
    residuals (a.slot.map r) (r ∘ a.padding) time (a.packet.map r), ())

@[csimp] private theorem run_eq : @packedRun = @fastRun := by
  funext h k a c
  refine Prod.ext ?_ rfl
  funext x r
  simp only [fastRun,plans_eq]

def block (c : Nat) : Block (Scalar c h) k (budget h) 2 where
  run := (a.packedRun c).1
  count := 49+h
  bounded _ _ := (count ..).le
  degree p low := by
    obtain ⟨t,time,ev⟩ := clock_poly c h
    refine ⟨residuals (a.slot.map p) (p ∘ a.padding) t (a.packet.map p),?_,?_⟩
    · rw [two_mul]
      exact degree (low _) (fun _ => low _) (fun _ => low _) (fun _ => low _)
        (fun _ => low _) time
        ⟨fun _ => low _,fun _ => low _,fun _ => low _,fun _ => low _⟩
    · intro x
      let r := eval x ∘ p
      change residuals (a.slot.map r) (r ∘ a.padding) (clock c h x) (a.packet.map r) = _
      rw [ev,eval_residuals]
      rfl

theorem correct (c : Nat) (n : Fin (2^h)) (r : Lane (Scalar c h) k) (s : Option Access)
    (typed : a.slot.map r = Cpu.Slot.encode (Scalar c h) s) :
    Vanish ((a.block c).run (point c h n) r) ↔
      ∃ t, Matches s t ∧ r ∘ a.padding = bits (Scalar c h) (padByte s t) ∧
        a.packet.map r = Packet.honest (Scalar c h) h (t,n.val) := by
  simp only [block,typed,clock_row]
  exact adapter_correct (FieldAt c h) s _ _ _

end Adapter
end Uxn.ZK.Proof.Universal.AdjacentAir.Padding
