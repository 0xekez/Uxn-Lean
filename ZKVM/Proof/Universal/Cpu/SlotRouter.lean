import ZKVM.Proof.Universal.Cpu.SlotKernel

/-! Public interface of the CPU-to-memory packet router. It validates
the controls independently of the CPU. Under the repeated CPU theorem
the outputs are exactly the ordered accesses of the host operation. -/
namespace Uxn.ZK.Proof.Universal.Cpu.SlotRouter
open Cpu.Air AdjacentAir AdjacentAir.Slots Geometry
variable {R : Type} {k c h : Nat}

def Valid [CommRing R] (u : Fin 16 → Fin 13 → Slot R) (s : Fin 16 → Signals R)
    (a : Fin 16 → Lane R 34) (o : Fin 16 → Slot R) : Prop :=
  (∀ i, s i = s 0) ∧ Vanish (s 0).validate ∧
  ∀ i, a i = Slot.layout.symm (select (u i) i) ∧ o i = route (s i) (a i) i

section
variable (src : Fin 13 → Slot (Fin k)) (ctrl : Signals (Fin k))
  (aux : Lane (Fin k) 34) (out : Slot (Fin k))

theorem accept_iff (height : 4 ≤ h) (b : Page h) (r : Fin 16 → Lane (Scalar c h) k) :
    (kernel src ctrl aux out c h).Accept b r ↔
      Valid (fun i j => (src j).map (r i)) (fun i => ctrl.map (r i))
        (fun i => r i ∘ aux) (fun i => out.map (r i)) := by
  have entry : Vanish ((kernel src ctrl aux out c h).entry.run (point c h (position b 0)) (r 0)) :=
    by simp [kernel,Block.empty,Vanish]
  have exit : Vanish ((kernel src ctrl aux out c h).exit.run (point c h (position b 15)) (r 15)) :=
    by simp [kernel,Block.empty,Vanish]
  simp only [Kernel.Accept,step_iff src ctrl aux out height,entry,exit,link_iff,true_and]
  constructor
  · rintro ⟨steps,links⟩
    refine ⟨?_,(steps 0).1,fun i => (steps i).2⟩
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (links i).symm.trans ih
  · rintro ⟨same,ok,w⟩
    refine ⟨fun i => ⟨?_,w i⟩,fun i => (same _).trans (same _).symm⟩
    have e : ctrl.map (r i) = ctrl.map (r 0) := same i
    rw [e]
    exact ok

theorem air_iff (height : 4 ≤ h) (m : Matrix c h k) :
    (kernel src ctrl aux out c h).air.Valid m ↔
      ∀ b : Page h, Valid (fun i j => (src j).map (read m (position b i)))
        (fun i => ctrl.map (read m (position b i)))
        (fun i => read m (position b i) ∘ aux)
        (fun i => out.map (read m (position b i))) := by
  rw [Kernel.valid_iff _ _ height]
  exact forall_congr' fun b => accept_iff src ctrl aux out height b _

end

def advice (R : Type) [Zero R] [One R] (xs : List Access) (i : Fin 16) : Lane R 34 :=
  Slot.layout.symm (Slot.encode R xs[i.val]?)

def result (R : Type) [Zero R] [One R] (m : Mode) (xs : List Access)
    (v k a b t : Byte) (i : Fin 16) : Slot R :=
  Slot.encode R (events m xs v k a b t)[i.val]?

section
variable [Field R] {u : Fin 16 → Fin 13 → Slot R} {s : Fin 16 → Signals R}
  {a : Fin 16 → Lane R 34} {o : Fin 16 → Slot R} {xs : List Access}

theorem valid_iff {m : Mode} {v d x y t : Byte}
    (size : xs.length ≤ 13) (hu : ∀ i j, u i j = Slot.encode R xs[j.val]?)
    (hs : ∀ i, s i = Signals.encode R m v d x y t) :
    Valid u s a o ↔ a = advice R xs ∧ o = result R m xs v d x y t := by
  have hm (i : Fin 16) : select (u i) i = Slot.encode R xs[i.val]? :=
    select_slots size (hu i) i
  constructor
  · rintro ⟨_,_,w⟩
    have ha : a = advice R xs := funext fun i =>
      (w i).1.trans (congrArg Slot.layout.symm (hm i))
    refine ⟨ha,?_⟩
    funext i
    rw [(w i).2,hs,ha,advice,route_typed]
    rfl
  · rintro ⟨rfl,rfl⟩
    refine ⟨fun i => (hs i).trans (hs 0).symm,
      (Signals.validate_iff _).mpr ⟨m,v,d,x,y,t,hs 0⟩,?_⟩
    intro i
    rw [hm,hs,advice,route_typed]
    exact ⟨rfl,rfl⟩

theorem typed_iff (size : xs.length ≤ 13) (hu : ∀ i j, u i j = Slot.encode R xs[j.val]?) :
    Valid u s a o ↔ ∃ m v d x y t, (∀ i, s i = Signals.encode R m v d x y t) ∧
      a = advice R xs ∧ o = result R m xs v d x y t := by
  constructor
  · intro ok
    obtain ⟨m,v,d,x,y,t,h⟩ := (Signals.validate_iff _).mp ok.2.1
    have hs := fun i => (ok.1 i).trans h
    exact ⟨m,v,d,x,y,t,hs,(valid_iff size hu hs).mp ok⟩
  · rintro ⟨m,v,d,x,y,t,hs,w⟩
    exact (valid_iff size hu hs).mpr w

theorem complete (size : xs.length ≤ 13) (hu : ∀ i j, u i j = Slot.encode R xs[j.val]?)
    (m : Mode) (v d x y t : Byte) :
    Valid u (fun _ => Signals.encode R m v d x y t) (advice R xs) (result R m xs v d x y t) :=
  (valid_iff size hu (fun _ => rfl)).mpr ⟨rfl,rfl⟩

end

end Uxn.ZK.Proof.Universal.Cpu.SlotRouter
