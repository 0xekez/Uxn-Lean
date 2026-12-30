import ZKVM.Transparent.OctetProduct
import ZKVM.Proof.Segmented.Gates.Boot

/-! For each public boot word, fold the 34 wires *before* interpolation.
One scalar column suffices on each of the three quotient cosets. -/
namespace Uxn.ZK.Transparent.BootFold
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Transform
open Proof.Universal.AdjacentAir BootSlots Proof.Universal.Adjacent
open Proof.Additive (Table Represents transfer_correct)
open Proof.Constraint (subspace outside)
open Polynomial
open private Proof.Segmented.Rows.vector Proof.Segmented.Rows.vector_get from ZKVM.Proof.Segmented.Rows
open private Proof.Segmented.Gates.Boot.Index Proof.Segmented.Gates.Boot.insert
  Proof.Segmented.Gates.Boot.targets Proof.Segmented.Gates.Boot.key
  Proof.Segmented.Gates.Boot.Valid Proof.Segmented.Gates.Boot.valid_insert
  from ZKVM.Proof.Segmented.Gates.Boot
open private Transform.normalized_recenter from ZKVM.Proof.Universal.Normalized

section
variable {K : Type} [Field K] {n : Nat}

private theorem linear (a z : K) (u v : Fin n → K) :
    fold z (List.ofFn fun i => a*u i - v i) =
      a * fold z (List.ofFn u) - fold z (List.ofFn v) := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    simp only [List.ofFn_succ,fold,ih]
    ring

private theorem polynomials (z : K) (xs : List K[X]) (h : Nat)
    (small : ∀ p ∈ xs, p.natDegree < 2^h) :
    ∃ p : K[X], p.natDegree < 2^h ∧ ∀ t, p.eval t = fold z (xs.map (eval t)) := by
  induction xs with
  | nil => exact ⟨0, by simp, fun _ => by simp [fold]⟩
  | cons p ps ih =>
    obtain ⟨q,deg,eq⟩ := ih fun r hr => small r (List.mem_cons_of_mem _ hr)
    exact ⟨p+q*C z, natDegree_add_le .. |>.trans_lt
      (max_lt (small p (List.mem_cons_self ..)) ((natDegree_mul_C_le ..).trans_lt deg)),
      fun t => by simp only [eval_add,eval_mul,eval_C,eq,List.map_cons,fold,mul_comm]⟩

private theorem zeros (z : K) (m : Nat) : fold z (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp [fold]
  | succ m ih => simp [List.replicate_succ,fold,ih]
end

variable {c h k : Nat} {z : Scalar c h} (plan : Evaluation z) (xs : Array Access)

private def source : Cells c h :=
  Coset.fill (d := h) fun i => match xs[i.val]? with
    | some a => plan.run (List.ofFn (BootSlots.encode (Scalar c h) (some a)))
    | none => 0

private theorem source_get (i : Fin (2^h)) :
    (source plan xs).get (row h i) =
      fold z (List.ofFn (BootSlots.encode (Scalar c h) xs[i.val]?)) := by
  unfold source
  erw [Coset.fill_get _ i]
  cases xs[i.val]? with
  | none => simp only [inactive,List.ofFn_const,zeros]
  | some a => exact plan.correct _

private def transform (t : Scalar c h) : Cells c h :=
  let u := subspace c 0 (h+1)
  let a := wordForward (normalizedPrepare u (outside c 0 (h+1))) (source plan xs)
  wordInverse 0 (normalizedPrepare u t) a a

private theorem transform_eq (size : xs.size ≤ 2^h) (t : Scalar c h) (i : Fin (2^h)) :
    (transform plan xs t).get (row h i) =
      fold z (List.ofFn (interpolate c h xs (atRow t i))) := by
  obtain ⟨q,low,eq⟩ := interpolate_small c h xs
  obtain ⟨p,small,ev⟩ := polynomials z (List.ofFn q) h (by
    intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact low j)
  have evaluate (u : Scalar c h) : p.eval u = fold z (List.ofFn (interpolate c h xs u)) := by
    rw [ev,List.map_ofFn,eq]
  have ok : Represents (subspace c 0 (h+1)) (outside c 0 (h+1)) (source plan xs) p := by
    intro a
    have value := source_get plan xs (index a)
    rw [row_index,← interpolation c xs size,← evaluate,point,row_index] at value
    exact value
  simp only [transform,wordInverse_eq,wordForward_eq,Transform.normalized_recenter,Transform.blend_at,zero_mul,add_zero]
  exact (transfer_correct small ok t (row h i)).trans (evaluate _)

private structure TableAt (c h : Nat) where
  index : Proof.Segmented.Gates.Boot.Index h
  values : Vector (Vector (Scalar c h) (2^h)) 3

open Proof.Segmented.Gates

private def addresses (c h : Nat) :=
  let step := Proof.Segmented.Gates.Boot.insert c h
  step (step (step ∅ 0) 1) 2

private theorem valid (t : Scalar c h) : Proof.Segmented.Gates.Boot.Valid t (addresses c h) := by
  unfold addresses
  apply Proof.Segmented.Gates.Boot.valid_insert
  apply Proof.Segmented.Gates.Boot.valid_insert
  apply Proof.Segmented.Gates.Boot.valid_insert
  intro a ha
  simp at ha

@[noinline] private def prepare : Option (TableAt c h) :=
  if xs.size ≤ 2^h then
    let u := subspace c 0 (h+1)
    let a := wordForward (normalizedPrepare u (outside c 0 (h+1))) (source plan xs)
    let cols := distribute 2 fun i =>
      let t := (Proof.Segmented.Gates.Boot.targets c h).get i
      Proof.Segmented.Rows.vector (d := h) (wordInverse 0 (normalizedPrepare u t) a a)
    some ⟨addresses c h,cols⟩
  else none

private def lookup (cache : Option (TableAt c h)) (t : Scalar c h) :=
  let key := Proof.Segmented.Gates.Boot.key t
  match cache.bind fun m => m.index[key]?.map fun a => m.values[a.1.val][a.2.val] with
  | some r => r
  | none => plan.run (List.ofFn (interpolate c h xs t))

private theorem lookup_eq (t : Scalar c h) :
    lookup plan xs (prepare plan xs) t = fold z (List.ofFn (interpolate c h xs t)) := by
  unfold lookup prepare
  dsimp only
  split_ifs with size
  · simp only [Option.bind_some]
    cases eq : (addresses c h)[Proof.Segmented.Gates.Boot.key t]? with
    | none => exact plan.correct _
    | some a =>
      simp only [Option.map_some,distribute_eq,Vector.getElem_ofFn]
      erw [Proof.Segmented.Rows.vector_get]
      have eq' := transform_eq plan xs size ((Proof.Segmented.Gates.Boot.targets c h).get a.1) a.2
      rw [valid t a eq] at eq'
      exact eq'
  · exact plan.correct _

open private BootSlots.highBasis from ZKVM.Proof.Universal.AdjacentAir.BootSlots.Region
open Proof.Universal.Cpu.Air
variable (x : PublicInput) (w : Cpu.Slot (Fin k))

@[noinline] def terms :=
  let data := (boot x).toArray
  let cache := prepare plan data
  let depth := h-(x.logSteps+4)
  let basis := BootSlots.highBasis c h
  let weights := Adjacent.PrefixPlan.prepare basis depth
  let center := basis.point (fun _ => true) + outside c 0 (h+1)
  let columns := Vector.ofFn (Cpu.Slot.layout.symm w)
  (fun (t : Scalar c h) (r : Lane (Scalar c h) k) =>
    let scale := 1 - weights.run depth (t-center)
    (scale * plan.run (List.ofFn (r ∘ columns.get)) - lookup plan data cache t) ::
      List.replicate 33 (0 : Scalar c h), ())

theorem terms_eq (t : Scalar c h) (r : Lane (Scalar c h) k) :
    fold z ((terms plan x w).1 t r) = fold z (residuals c h x w t r) := by
  simp only [terms,fold,zeros,mul_zero,add_zero,Evaluation.correct,lookup_eq,
    BootSlots.residuals_eq,linear,BootSlots.suffix,Adjacent.PrefixPlan.run_eq _ _ _ _ le_rfl]
  have eq : (Vector.ofFn (Cpu.Slot.layout.symm w)).get = Cpu.Slot.layout.symm w := by
    funext j
    exact Vector.getElem_ofFn j.isLt
  rw [eq]
  rfl

theorem terms_length (t : Scalar c h) (r : Lane (Scalar c h) k) :
    ((terms plan x w).1 t r).length = (residuals c h x w t r).length := by
  simp only [terms,List.length_cons,List.length_replicate,BootSlots.residuals_eq,List.length_ofFn]

end Uxn.ZK.Transparent.BootFold
