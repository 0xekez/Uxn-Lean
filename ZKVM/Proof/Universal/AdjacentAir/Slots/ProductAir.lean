import ZKVM.Proof.Universal.AdjacentAir.Slots.Product

/-! Instantiation of the repeated kernel on arbitrary physical columns.
The step has 48 arithmetic residuals. A 33-lane linear multiplexer
selects the factor bit and shifts the product term by the slot index. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Slots.Product
open Cpu.Air Geometry Polynomial
variable {R S : Type} {c h k n m : Nat}

theorem append_eq {a b : Lane R n} {x y : Lane R m} :
    Fin.append a x = Fin.append b y ↔ a = b ∧ x = y := by
  constructor
  · exact fun eq => ⟨funext fun i => by simpa using congrFun eq (i.castAdd m),
      funext fun i => by simpa using congrFun eq (i.natAdd n)⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem append_map (g : R → S) (a : Lane R n) (x : Lane R m) :
    g ∘ Fin.append a x = Fin.append (g ∘ a) (g ∘ x) := by
  funext i
  cases i using Fin.addCases <;> simp

private theorem shared_map (g : R → S) (a : Shared R) :
    shared.symm (a.map g) = g ∘ shared.symm a := by
  change Fin.append (g ∘ a.x) (Fin.append (g ∘ a.y) (g ∘ a.product)) =
      g ∘ Fin.append a.x (Fin.append a.y a.product)
  rw [append_map,append_map]

variable (w : Row (Fin k)) (c h : Nat)

def arithmetic : Block (Scalar c h) k (budget h) 2 where
  run _ r := (w.map r).residuals
  count := 48
  bounded x r := by simp [Row.residuals,Add.residuals,Cpu.Air.Scan.residuals]
  degree p low := by
    refine ⟨(w.map p).residuals,?_,?_⟩
    · rw [two_mul]
      apply quadratic_append.mpr
      refine ⟨?_,Add.degree (fun i => low (w.acc i)) (fun i => low (w.shifted i))
        (by simp) (fun i => low (w.stage.carry i))⟩
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact degree_sub ((low (w.stage.term i)).trans (Nat.le_add_right _ _))
        (natDegree_mul_le.trans (Nat.add_le_add (low (w.shared.x i)) (low w.bit)))
    · intro x
      simp only [Row.residuals,List.map_append,List.map_ofFn,Add.eval_residuals,eval_zero]
      simp only [Function.comp_def,eval_sub,eval_mul]
      rfl

def select (s : Fin 16) : Port (Scalar c h) k 33 where
  run r := Fin.append (fun _ : Fin 1 => r (w.shared.y s))
    (Cpu.Air.Mul.pad s.val (r ∘ w.stage.term))
  degree d p low := by
    let term : Lane (Scalar c h)[X] 16 := p ∘ w.stage.term
    refine ⟨Fin.append (fun _ : Fin 1 => p (w.shared.y s)) (Cpu.Air.Mul.pad s.val term),?_,?_⟩
    · intro i
      cases i using Fin.addCases (m := 1) (n := 32) with
      | left i => rw [Fin.append_left]; exact low _
      | right i =>
        rw [Fin.append_right]
        exact Cpu.Air.Mul.pad_degree s.val (x := term) (fun _ => low _) _
    · intro x
      rw [append_map,Cpu.Air.Mul.eval_pad]
      rfl

def tapped : Port (Scalar c h) k 33 :=
  Port.pick (Fin.append (fun _ : Fin 1 => w.bit) w.shifted)

def initial : Block (Scalar c h) k (budget h) 1 where
  run _ r := List.ofFn (r ∘ w.acc)
  count := 32
  bounded _ _ := List.length_ofFn.le
  degree p low := by
    refine ⟨List.ofFn (p ∘ w.acc),?_,?_⟩
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      rw [one_mul]
      exact low _
    · intro x
      rw [List.map_ofFn]
      rfl

def advancePort : Port (Scalar c h) k 32 where
  run r := (w.map r).advance
  degree d p low := by
    refine ⟨(w.map p).advance,Add.output_degree (fun i => low (w.acc i))
      (fun i => low (w.shifted i)) (by simp) (fun i => low (w.stage.carry i)),?_⟩
    intro x
    rw [Row.advance,Row.advance,Add.eval_output,eval_zero]
    rfl

def final : Block (Scalar c h) k (budget h) 1 where
  run _ r := List.ofFn fun i => (advancePort w c h).run r i - r (w.shared.product i)
  count := 32
  bounded _ _ := List.length_ofFn.le
  degree p low := by
    obtain ⟨a,deg,ev⟩ := (advancePort w c h).degree _ p low
    refine ⟨List.ofFn (fun i => a i - p (w.shared.product i)),?_,?_⟩
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      rw [one_mul]
      exact degree_sub (deg i) (low _)
    · intro x
      rw [ev,List.map_ofFn]
      simp only [Function.comp_def,eval_sub]

def kernel : Kernel c h k 96 where
  step := (arithmetic w c h).append (mux c h (select w c h) (tapped w c h))
  entry := initial w c h
  exit := final w c h
  input := (Port.pick (shared.symm w.shared)).append (Port.pick w.acc)
  output := (Port.pick (shared.symm w.shared)).append (advancePort w c h)

variable {c h}

theorem mux_ok (height : 4 ≤ h) (b : Page h) (i : Fin 16) (r : Lane (Scalar c h) k) :
    Vanish ((mux c h (select w c h) (tapped w c h)).run (point c h (position b i)) r) ↔
      (w.map r).bit = (w.map r).shared.y i ∧
      (w.map r).shifted = Cpu.Air.Mul.pad i.val (w.map r).stage.term := by
  rw [mux_iff height,slot_position,tapped,Port.pick,select]
  dsimp only; rw [append_map (n := 1) (m := 32),append_eq (n := 1) (m := 32)]
  apply and_congr _ Iff.rfl
  exact ⟨fun eq => congrFun eq 0,fun eq => funext fun _ => eq⟩

theorem link_ok (a b : Lane (Scalar c h) k) :
    (kernel w c h).output.run a = (kernel w c h).input.run b ↔
    (w.map a).shared = (w.map b).shared ∧ (w.map a).advance = (w.map b).acc := by
  simp only [kernel,Port.append,Port.pick,← shared_map]
  rw [append_eq (n := 64) (m := 32),Equiv.apply_eq_iff_eq]
  rfl

theorem accept_iff (height : 4 ≤ h) (b : Page h) (v : Fin 16 → Lane (Scalar c h) k) :
    (kernel w c h).Accept b v ↔ Valid (fun i => w.map (v i)) := by
  have entry :
      Vanish ((kernel w c h).entry.run (point c h (position b 0)) (v 0)) ↔
      (w.map (v 0)).acc = fun _ => 0 := by
    rw [funext_iff]
    exact vanish_ofFn
  have exit :
      Vanish ((kernel w c h).exit.run (point c h (position b 15)) (v 15)) ↔
      (w.map (v 15)).advance = (w.map (v 15)).shared.product := by
    rw [funext_iff]
    simp only [kernel,final,vanish_ofFn,sub_eq_zero]
    rfl
  rw [Kernel.Accept,entry,exit,Valid]
  simp only [link_ok]
  apply and_congr_left
  intro _
  simp only [kernel,Block.append,vanish_append,mux_ok w height,arithmetic]

end Uxn.ZK.Proof.Universal.AdjacentAir.Slots.Product
