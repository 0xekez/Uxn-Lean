import ZKVM.Proof.Universal.AdjacentAir.Combine

/-! Each UXN tick has sixteen consecutive physical rows. A polynomial
selector for the low four bits lets an otherwise uniform kernel see
different linear inputs at each slot. The routing needs no new shifts. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Slots
open Geometry Cpu.Air Adjacent Polynomial
variable {c h k l : Nat}

abbrev Page (h : Nat) := Fin (2^h/16)

def position (b : Page h) (s : Fin 16) : Fin (2^h) :=
  ⟨16*b.val+s.val,by have := b.isLt; omega⟩

def slot (n : Fin (2^h)) : Fin 16 := ⟨n.val % 16,by omega⟩

theorem size (height : 4 ≤ h) : 2^h = 16*(2^h/16) := by
  have eq : 2^h = 16*2^(h-4) := by
    rw [show 16 = 2^4 by decide,← Nat.pow_add,Nat.add_sub_of_le height]
  rw [eq,Nat.mul_div_cancel_left _ (by decide)]

def page (height : 4 ≤ h) (n : Fin (2^h)) : Page h :=
  ⟨n.val/16,by have := size height; omega⟩

@[simp] theorem position_slot (height : 4 ≤ h) (n : Fin (2^h)) :
    position (page height n) (slot n) = n := Fin.ext (by simp [position,page,slot]; omega)

@[simp] theorem slot_position (b : Page h) (s : Fin 16) : slot (position b s) = s :=
  Fin.ext (by simp [slot,position])

@[simp] theorem page_position (height : 4 ≤ h) (b : Page h) (s : Fin 16) :
    page height (position b s) = b :=
  Fin.ext (by simp [page,position]; omega)

private theorem bit (n : Fin (2^h)) (i : Nat) (lt : i < 4) :
    (slot n).val.testBit i = n.val.testBit i := by
  change (n.val % 2^4).testBit i = _
  rw [Nat.testBit_mod_two_pow,decide_eq_true lt,Bool.true_and]

theorem inside {n : Fin (2^h)} {i : Fin h} (carry : Turns n.val i.val) :
    i.val < 4 ↔ (slot n).val < 15 := by
  constructor
  · intro lt
    by_contra outside
    have top : (slot n).val = 2^4-1 := by omega
    have eq := bit n i.val lt
    rw [top,Nat.testBit_two_pow_sub_one,decide_eq_true lt,carry.1] at eq
    contradiction
  · intro small
    by_contra hi
    have eq : (slot n).val = 2^4-1 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_two_pow_sub_one]
      by_cases lt : j < 4
      · rw [bit n j lt,carry.2 j (by omega),decide_eq_true lt]
      · rw [Nat.testBit_lt_two_pow (show (slot n).val < 2^j from
            Nat.lt_of_lt_of_le (show (slot n).val < 2^4 from (slot n).isLt)
              (Nat.pow_le_pow_right (by decide) (by omega))),decide_eq_false lt]
    omega

def mark (c h : Nat) (s : Fin 16) : Scalar c h → Scalar c h :=
  selector c h 4 fun i => s.val.testBit i.val

theorem mark_poly (c h : Nat) (s : Fin 16) :
    ∃ p : (Scalar c h)[X], p.natDegree ≤ budget h ∧ ∀ x, mark c h s x = p.eval x := by
  obtain ⟨p,low,eval⟩ := selector_poly c h 4 (fun i => s.val.testBit i.val)
  exact ⟨p,by unfold budget; omega,eval⟩

theorem mark_point (c : Nat) (height : 4 ≤ h) (n : Fin (2^h)) (s : Fin 16) :
    mark c h s (point c h n) = if slot n = s then 1 else 0 := by
  have ok : Match 4 (fun i : Fin h => s.val.testBit i.val) (row h n) ↔ slot n = s := by
    constructor
    · intro same
      apply row_injective 4
      funext i
      rw [row,row,bit n _ i.isLt]
      exact same ⟨i.val,i.isLt.trans_le height⟩ i.isLt
    · rintro rfl i lt
      exact (bit n _ lt).symm
  rw [mark,point,selector_point]
  split
  · next h => rw [if_pos (ok.mp h)]
  · next h => rw [if_neg (mt ok.mpr h)]

private def plan (c h : Nat) :=
  PrefixPlan.prepare (Constraint.subspace c 0 (h+1)) 4

private def center (c h : Nat) (s : Fin 16) : Scalar c h :=
  (grid c (slots h)).privatePoint (fun i => s.val.testBit i.val)

private theorem mark_eq (c h : Nat) (s : Fin 16) (x : Scalar c h) :
    (plan c h).run 4 (x - center c h s) = mark c h s x :=
  PrefixPlan.run_eq (Constraint.subspace c 0 (h+1)) _ _ _ le_rfl _ _

private def guardRun (s : Fin 16) (b : Block (Scalar c h) k (budget h) 1)
    (x : Scalar c h) (r : Lane (Scalar c h) k) :=
  (b.run x r).map (mark c h s x * ·)

private abbrev guardPacked (s : Fin 16) (b : Block (Scalar c h) k (budget h) 1) :=
  (guardRun s b, ())

@[noinline] private def guardFast (s : Fin 16) (b : Block (Scalar c h) k (budget h) 1) :
    (Scalar c h → Lane (Scalar c h) k → List (Scalar c h)) × Unit :=
  let p := plan c h
  let t := center c h s
  (fun x r =>
    let weight := p.run 4 (x - t)
    (b.run x r).map (weight * ·), ())

@[csimp] private theorem guard_eq : @guardPacked = @guardFast := by
  funext c h k s b
  refine Prod.ext ?_ rfl
  funext x r
  simp only [guardRun,guardFast,mark_eq]

private def muxRun (c h : Nat) (src : Fin 16 → Port (Scalar c h) k l)
    (dst : Port (Scalar c h) k l) (x : Scalar c h) (r : Lane (Scalar c h) k) :=
  let marks := Vector.ofFn fun i => mark c h i x
  List.ofFn fun j => dst.run r j - ∑ i : Fin 16, marks[i.val] * (src i).run r j

private abbrev muxPacked (c h : Nat) (src : Fin 16 → Port (Scalar c h) k l)
    (dst : Port (Scalar c h) k l) := (muxRun c h src dst, ())

@[noinline] private def muxFast (c h : Nat) (src : Fin 16 → Port (Scalar c h) k l)
    (dst : Port (Scalar c h) k l) :
    (Scalar c h → Lane (Scalar c h) k → List (Scalar c h)) × Unit :=
  let p := plan c h
  let t := Vector.ofFn (center c h)
  let input := Vector.ofFn src
  (fun x r =>
    let weights := t.map (fun a => p.run 4 (x - a))
    let ports := input.map (fun a => a.run r)
    let out := dst.run r
    List.ofFn fun j => out j - ∑ i : Fin 16, weights[i.val] * ports[i.val] j, ())

@[csimp] private theorem mux_eq : @muxPacked = @muxFast := by
  funext k l c h src dst
  refine Prod.ext ?_ rfl
  funext x r
  simp only [muxRun,muxFast,Vector.getElem_map,Vector.getElem_ofFn,mark_eq]

def guard (s : Fin 16) (b : Block (Scalar c h) k (budget h) 1) :
    Block (Scalar c h) k (budget h) 2 where
  run := (guardPacked s b).1
  count := b.count
  bounded x r := by simpa [guardPacked,guardRun] using b.bounded x r
  degree p low := by
    obtain ⟨a,small,eval⟩ := mark_poly c h s
    obtain ⟨qs,deg,ev⟩ := b.degree p low
    refine ⟨qs.map (a * ·),?_,?_⟩
    · intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      rw [two_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add small (by simpa using deg r hr))
    · intro x
      simp only [guardRun,ev]
      simp only [eval,List.map_map,Function.comp_def,eval_mul]

theorem guard_iff (height : 4 ≤ h) (n : Fin (2^h)) (s : Fin 16)
    (b : Block (Scalar c h) k (budget h) 1) (r : Lane (Scalar c h) k) :
    Vanish ((guard s b).run (point c h n) r) ↔ (slot n = s → Vanish (b.run (point c h n) r)) := by
  simp only [guard,guardRun,mark_point c height]
  by_cases hi : slot n = s <;> simp [hi,Vanish]

/-- Multiplex a linear port, using the public slot to select a different
wiring at each row. The selector table is shared across the entire port. -/
def mux (c h : Nat) (src : Fin 16 → Port (Scalar c h) k l) (dst : Port (Scalar c h) k l) :
    Block (Scalar c h) k (budget h) 2 where
  run := (muxPacked c h src dst).1
  count := l
  bounded _ _ := List.length_ofFn.le
  degree p low := by
    choose a small eval using mark_poly c h
    choose u deg ev using fun i => (src i).degree _ _ low
    obtain ⟨v,dv,ve⟩ := dst.degree _ _ low
    refine ⟨List.ofFn (fun j => v j - ∑ i : Fin 16, a i * u i j),?_,?_⟩
    · intro q hq
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      rw [two_mul]
      apply degree_sub ((dv j).trans (Nat.le_add_right _ _))
      exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        natDegree_mul_le.trans (Nat.add_le_add (small i) (deg i j))
    · intro x
      simp only [muxRun,ve,ev]
      simp only [eval,List.map_ofFn,Vector.getElem_ofFn,Function.comp_def,eval_sub,
        eval_finsetSum,eval_mul]

theorem mux_iff (height : 4 ≤ h) (n : Fin (2^h)) (src : Fin 16 → Port (Scalar c h) k l)
    (dst : Port (Scalar c h) k l) (r : Lane (Scalar c h) k) :
    Vanish ((mux c h src dst).run (point c h n) r) ↔ dst.run r = (src (slot n)).run r := by
  simp [mux,muxRun,vanish_ofFn,mark_point c height,ite_mul,sub_eq_zero,funext_iff]

end Uxn.ZK.Proof.Universal.AdjacentAir.Slots
