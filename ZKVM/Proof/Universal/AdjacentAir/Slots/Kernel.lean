import ZKVM.Proof.Universal.AdjacentAir.Slots.Gate

/-! A sixteen-stage kernel has the same shifts as the ordinary trace.
Carries beyond bit three are disabled, breaking the translated edge
between independent pages. No wraparound or extra openings are needed. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Slots
open Geometry Cpu.Air Adjacent Polynomial
variable {c h k l : Nat}

structure Kernel (c h k l : Nat) where
  step : Block (Scalar c h) k (budget h) 2
  entry : Block (Scalar c h) k (budget h) 1
  exit : Block (Scalar c h) k (budget h) 1
  input : Port (Scalar c h) k l
  output : Port (Scalar c h) k l

namespace Kernel
variable (v : Kernel c h k l) (m : Matrix c h k)

def body := v.step.append ((guard 0 v.entry).append (guard 15 v.exit))

def links : Layout c h k l where
  body := v.body
  entry := Block.empty
  exit := Block.empty
  input := v.input
  output := v.output

def run : Fin (h+1) → Scalar c h → Lane (Scalar c h) k → Lane (Scalar c h) k → List (Scalar c h) :=
  Fin.cases (fun x r _ => v.body.run x r)
    (fun i x r s => if i.val < 4 then v.links.link i x r s else [])

private abbrev packedRun := (v.run, ())

@[noinline] private def fastRun :
    (Fin (h+1) → Scalar c h → Lane (Scalar c h) k → Lane (Scalar c h) k → List (Scalar c h)) × Unit :=
  let w := Layout.prepare c h
  let layout := v.links
  (Fin.cases (fun x r _ => v.body.run x r)
    (fun i x r s => if i.val < 4 then layout.preparedLink w i x r s else []), ())

@[csimp] private theorem run_eq : @packedRun = @fastRun := by
  funext c h k l v
  refine Prod.ext ?_ rfl
  funext i x r s
  cases i using Fin.cases with
  | zero => simp only [run,fastRun,Fin.cases_zero]
  | succ i => simp only [run,fastRun,Fin.cases_succ,Layout.preparedLink_eq]

def air : Air (grid c (slots h)) (Fin k) where
  run := v.packedRun.1
  count := max v.body.count l
  bounded s x r t := by
    cases s using Fin.cases with
    | zero => exact (v.body.bounded _ _).trans (le_max_left ..)
    | succ i =>
      simp only [run,Fin.cases_succ]
      split
      · rw [Layout.link,List.length_ofFn]
        exact le_max_right ..
      · exact Nat.zero_le _
  degree i p low := by
    rw [Geometry.size] at low ⊢
    have bp : Bounded (budget h) p := fun j => Nat.le_sub_one_of_lt (low j)
    cases i using Fin.cases with
    | zero =>
      obtain ⟨ps,deg,ev⟩ := v.body.degree p bp
      refine ⟨ps,fun q mem => ?_,ev⟩
      have := deg q mem
      have := Nat.two_pow_pos h
      unfold budget at *
      omega
    | succ i =>
      by_cases lt : i.val < 4
      · simp only [run,Fin.cases_succ,if_pos lt]
        exact v.links.link_degree i _ p bp
      · exact ⟨[],by simp,by simp [run,lt]⟩

def pageRows (b : Page h) (s : Fin 16) := read m (position b s)

def Accept (b : Page h) (r : Fin 16 → Lane (Scalar c h) k) : Prop :=
  (∀ s, Vanish (v.step.run (point c h (position b s)) (r s))) ∧
  Vanish (v.entry.run (point c h (position b 0)) (r 0)) ∧
  Vanish (v.exit.run (point c h (position b 15)) (r 15)) ∧
  ∀ i : Fin 15, v.output.run (r i.castSucc) = v.input.run (r i.succ)

theorem step_iff (height : 4 ≤ h) (b : Page h) (s : Fin 16) :
    Vanish (v.air.values m 0 (row h (position b s))) ↔
    Vanish (v.step.run (point c h (position b s)) (pageRows m b s)) ∧
    (s = 0 → Vanish (v.entry.run (point c h (position b s)) (pageRows m b s))) ∧
    (s = 15 → Vanish (v.exit.run (point c h (position b s)) (pageRows m b s))) := by
  change Vanish (v.body.run (point c h (position b s)) (pageRows m b s)) ↔ _
  simp only [body,Block.append,vanish_append,guard_iff height,slot_position]

theorem link_iff (i : Fin h) (n : Fin (2^h)) :
    Vanish (v.air.values m i.succ (row h n)) ↔
      ∀ (_ : i.val < 4) (carry : Turns n.val i.val),
        v.output.run (read m n) = v.input.run (read m ⟨n.val+1,carry.inside⟩) := by
  change Vanish (v.run i.succ (point c h n) (read m n)
    (fun j => m j ((grid c (slots h)).source i.succ (row h n)))) ↔ _
  by_cases lt : i.val < 4
  · by_cases hc : Turns n.val i.val
    · simp only [run,Fin.cases_succ,if_pos lt,Layout.link,vanish_ofFn,point,carry_point,
        if_pos hc,one_mul,source_next c n i hc,links,sub_eq_zero]
      exact ⟨fun same _ _ => funext same,fun same => congrFun (same lt hc)⟩
    · simp [run,lt,Layout.link,Vanish,point,carry_point,hc]
  · simp [run,lt,Vanish]

theorem valid_iff (height : 4 ≤ h) :
    v.air.Valid m ↔ ∀ b, v.Accept b (pageRows m b) := by
  constructor
  · intro ok b
    have per s := (v.step_iff m height b s).mp (ok 0 _)
    refine ⟨fun s => (per s).1,(per 0).2.1 rfl,(per 15).2.2 rfl,fun i => ?_⟩
    let n := position b i.castSucc
    have next : n.val+1 < 2^h := by
      have bounds := (position b i.succ).isLt
      simp only [n,position,Fin.val_castSucc,Fin.val_succ] at *
      omega
    obtain ⟨j,turn⟩ := exists_turn n next
    have small := (inside turn).mpr (by simp [n])
    have eq : (⟨n.val+1,next⟩ : Fin (2^h)) = position b i.succ :=
      Fin.ext (by simp [n,position,Nat.add_assoc])
    have step := (v.link_iff m j n).mp (ok j.succ _) small turn
    rw [eq] at step
    exact step
  · intro ok i a
    obtain ⟨n,rfl⟩ := (order h).surjective a
    have checks := ok (page height n)
    cases i using Fin.cases with
    | zero =>
      change Vanish (v.air.values m 0 (row h n))
      have here := (v.step_iff m height (page height n) (slot n)).mpr
        ⟨checks.1 _,fun eq => eq.symm ▸ checks.2.1,fun eq => eq.symm ▸ checks.2.2.1⟩
      simpa using here
    | succ i =>
      apply (v.link_iff m i n).mpr
      intro lt turn
      let s : Fin 15 := ⟨(slot n).val,(inside turn).mp lt⟩
      have cur : position (page height n) s.castSucc = n := position_slot height n
      have next : position (page height n) s.succ = ⟨n.val+1,turn.inside⟩ :=
        Fin.ext (by simp [position,page,s,slot]; omega)
      have step := checks.2.2.2 s
      rw [pageRows,pageRows,cur,next] at step
      exact step

end Kernel
end Uxn.ZK.Proof.Universal.AdjacentAir.Slots
