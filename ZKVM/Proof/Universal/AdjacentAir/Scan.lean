import ZKVM.Proof.Universal.AdjacentAir.Path
import ZKVM.Proof.Universal.AdjacentAir.Combine
import ZKVM.Proof.Universal.MemoryAir.Product

/-!
Two linked product columns on the common grid. Each stream selects
its packet bits from any fixed columns and uses two accumulator cells.
All packet typing and padding conditions belong to the base layout.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Scan
open Geometry Cpu.Air Polynomial MemoryAir Adjacent
variable {K : Type} {c h k b d : Nat}

structure Stream (k b : Nat) where
  packet : Packet (Fin k) b
  before : Fin k
  after : Fin k

abbrev Wiring (k b : Nat) := Fin 2 → Stream k b

def Stream.get (s : Stream k b) (r : Lane K k) : Packet K b := s.packet.map r

theorem Stream.small [CommRing K] (s : Stream k b) {p : Lane K[X] k} (low : Bounded d p) :
    (s.get p).Small d :=
  ⟨fun _ => low _,fun _ => low _,fun _ => low _,fun _ => low _⟩

variable (w : Wiring k b)

def body [Field K] (basis : Lane K (33+b)) (z : K) (d : Nat) : Block K k d 2 where
  run _ r := List.ofFn fun j => update basis z ((w j).get r) (r (w j).before) (r (w j).after)
  count := 2
  bounded _ _ := by simp
  degree p low := by
    refine ⟨List.ofFn (fun j =>
      update (C ∘ basis) (C z) ((w j).get p) (p (w j).before) (p (w j).after)),?_,?_⟩
    · intro q hq
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      rw [two_mul]
      exact update_degree basis z ((w j).small low) (low _) (low _)
    · intro x
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      exact (eval_update x basis z ((w i).get p) _ _).symm

def entry [Field K] (d : Nat) : Block K k d 1 where
  run _ r := List.ofFn fun j => r (w j).before - 1
  count := 2
  bounded _ _ := by simp
  degree p low := by
    refine ⟨List.ofFn (fun j => p (w j).before - 1),?_,?_⟩
    · intro q hq
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      rw [one_mul]
      exact degree_sub (low _) (by simp)
    · intro x
      simp

def exit [Field K] (d : Nat) : Block K k d 1 where
  run _ r := [r (w 0).after - r (w 1).after]
  count := 1
  bounded _ _ := Nat.le_refl _
  degree p low := by
    refine ⟨[p (w 0).after - p (w 1).after],?_,?_⟩
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      rw [one_mul]
      exact degree_sub (low _) (low _)
    · intro x
      simp

def layout (c h : Nat) (z : Scalar c h) : Layout c h k 2 where
  body := body w (basis (FieldAt c h) (33+b)) z (budget h)
  entry := entry w (budget h)
  exit := exit w (budget h)
  input := Port.pick fun j => (w j).before
  output := Port.pick fun j => (w j).after

variable (m : Matrix c h k)

def before (j : Fin 2) (n : Fin (2^h)) := read m n (w j).before
def after (j : Fin 2) (n : Fin (2^h)) := read m n (w j).after
def data (j : Fin 2) (n : Fin (2^h)) :=
  linear (basis (FieldAt c h) (33+b)) ((w j).get (read m n))

def Connected : Prop :=
  (∀ j, before w m j (start h) = 1) ∧
  ∀ j (i : Fin (2^h)) (next : i.val+1 < 2^h), after w m j i = before w m j ⟨i.val+1,next⟩

theorem valid_iff (z : Scalar c h) :
    (layout w c h z).air.Valid m ↔ Connected w m ∧
    ∃ t, ∀ j, Accumulates z (List.ofFn (data w m j)) (List.ofFn (after w m j)) 1 t := by
  rw [Layout.valid_iff,Layout.Sequential]
  simp only [layout,body,entry,exit,Port.pick,vanish_ofFn,MemoryAir.update,sub_eq_zero]
  constructor
  · rintro ⟨recurs,init,end_,links⟩
    have wired : Connected w m := ⟨init,fun j i next => congrFun (links i next) j⟩
    have finish : after w m 0 (stop h) = after w m 1 (stop h) :=
      sub_eq_zero.mp (end_ _ List.mem_cons_self)
    refine ⟨wired,after w m 1 (stop h),fun j => ?_⟩
    apply (scan_iff z _ _ (before w m j) _ (wired.1 j) (wired.2 j)).mpr
    refine ⟨fun i => recurs i j,?_⟩
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl
    · exact finish
    · rfl
  · rintro ⟨wired,t,acc⟩
    have ok j := (scan_iff z t _ (before w m j) _ (wired.1 j) (wired.2 j)).mp (acc j)
    refine ⟨fun i j => (ok j).1 i,wired.1,?_,fun i next => funext fun j => wired.2 j i next⟩
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact sub_eq_zero.mpr ((ok 0).2.trans (ok 1).2.symm)

def products : List (Scalar c h) × List (Scalar c h) :=
  (List.ofFn (after w m 0),List.ofFn (after w m 1))

theorem checked_iff (z : Scalar c h) (events : Fin 2 → Lane Entry (2^h))
    (typed : ∀ j n, (w j).get (read m n) = Packet.honest (Scalar c h) b (events j n))
    (bound : ∀ j n, (events j n).2 < 2^b) :
    (layout w c h z).air.Valid m ↔ Connected w m ∧
      MemoryPackets.Checked (MemoryPackets.encode (FieldAt c h))
        (List.ofFn (events 0)) (List.ofFn (events 1)) z (products w m) := by
  have same (j : Fin 2) : (List.ofFn (events j)).map (MemoryPackets.encode (FieldAt c h)) =
      List.ofFn (data w m j) := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext n
    rw [data,typed,linear_correct _ _ (bound j n)]
    rfl
  rw [valid_iff,MemoryPackets.Checked,same,same]
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  constructor
  · intro both
    exact ⟨both 0,both 1⟩
  · rintro ⟨a,b⟩ j
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl|rfl
    · exact a
    · exact b

end Uxn.ZK.Proof.Universal.AdjacentAir.Scan
