import ZKVM.Proof.Universal.AdjacentAir.Memory.Columns

/-!
At row zero the old byte is constrained directly at the boundary.
Subtracting the public first-row indicator from the strict-order gate
allows the prover to copy the first address and clock into an artificial
predecessor. Every later row satisfies the unchanged transition equations.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Memory
open Cpu.Air MemoryAir Proximity Polynomial
variable {R : Type} {d h : Nat}

def seed (q : Packet R h) : Packet R h := {q with new := q.old}

def transition [CommRing R] (first : R) (p : Packet R h) (r : BootRow R h) : List R :=
  let q := r.packet
  let reset := r.link.address (Fin.last 17)
  let later := r.link.time (Fin.last h)
  Packet.residuals q r.range ++
    (Less.residuals p.addr q.addr r.link.address ++ Less.residuals p.time q.time r.link.time ++
      ([(1-reset)*(1-later) - first] ++
        List.ofFn (fun i => (1-reset)*(p.addr i - q.addr i)) ++
        List.ofFn (fun i => q.old i - (p.new i + reset*(0 - p.new i)))))

theorem transition_regular [CommRing R] (p : Packet R h) (r : BootRow R h) :
    transition 0 p r = MemoryAir.Row.residuals (some p) r.expand := by
  simp only [transition,sub_zero]
  rfl

theorem transition_length [CommRing R] (first : R) (p : Packet R h) (r : BootRow R h) :
    (transition first p r).length = 97+2*h := by
  simp only [transition,Packet.residuals,Less.residuals,bitChecks,List.length_append,
    List.length_ofFn,List.length_cons,List.length_nil]
  omega

theorem first_sound [Field R] (p : Packet R h) (r : BootRow R h)
    (ok : Vanish (transition 1 p r)) (start : Vanish (List.ofFn r.packet.old)) :
    Vanish (MemoryAir.Row.residuals none r.expand) := by
  rw [MemoryAir.Row.residuals,vanish_append]
  refine ⟨(vanish_append.mp ok).1,?_⟩
  simpa only [MemoryAir.Row.transitionChecks,first,BootRow.expand,sub_zero] using start

theorem first_complete (f : Binary) (r : BootRow f.K h)
    (ok : Vanish (MemoryAir.Row.residuals none r.expand))
    (empty : r.link = ⟨fun _ => 0,fun _ => 0⟩) :
    Vanish (transition 1 (seed r.packet) r) ∧ Vanish (List.ofFn r.packet.old) := by
  rw [MemoryAir.Row.residuals,vanish_append] at ok
  have packetOk : Vanish (Packet.residuals r.packet r.range) := ok.1
  obtain ⟨q,_,eq,_⟩ := (Packet.correct f _ _).mp packetOk
  have eqCheck {n : Nat} (x : BitVec n) :
      Vanish (Less.residuals (bits f.K x) (bits f.K x) (fun _ => 0)) := by
    rw [Less.correct]
    funext i
    simp [Less.honest,liftBit]
  constructor
  · simp only [transition,vanish_append,seed,empty]
    refine ⟨packetOk,⟨?_,?_⟩,?_⟩
    · rw [eq]; exact eqCheck _
    · rw [eq]; exact eqCheck _
    · simp [Vanish]
  · simpa only [MemoryAir.Row.transitionChecks,first,BootRow.expand,sub_zero] using ok.2

theorem transition_degree [CommRing R] {first : R[X]} {p : Packet R[X] h} {r : BootRow R[X] h}
    (hf : first.natDegree ≤ d) (hp : p.Small d) (hr : r.expand.Small d) :
    Quadratic d (transition first p r) := by
  obtain ⟨hq,range,_,hw⟩ := hr
  change r.packet.Small d at hq
  change r.link.Small d at hw
  simp only [transition,quadratic_append]
  refine ⟨Packet.degree hq range,⟨Less.degree hp.1 hq.1 hw.1,
    Less.degree hp.2.2.2 hq.2.2.2 hw.2⟩,⟨?_,?_⟩,?_⟩
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact degree_sub (natDegree_mul_le.trans (Nat.add_le_add (degree_sub (by simp) (hw.1 _))
      (degree_sub (by simp) (hw.2 _)))) (hf.trans (Nat.le_add_right ..))
  · intro x mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact natDegree_mul_le.trans (Nat.add_le_add (degree_sub (by simp) (hw.1 _))
      (degree_sub (hp.1 i) (hq.1 i)))
  · intro x mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact degree_sub ((hq.2.1 i).trans (Nat.le_add_right ..))
      ((natDegree_add_le _ _).trans (max_le ((hp.2.2.1 i).trans (Nat.le_add_right ..))
        (natDegree_mul_le.trans (Nat.add_le_add (hw.1 _) (degree_sub (by simp) (hp.2.2.1 i))))))

def mapSorted {S : Type} (g : R → S) (r : BootRow R h) : BootRow S h :=
  ⟨r.packet.map g,g ∘ r.range,r.link.map g⟩

theorem transition_eval [CommRing R] (x : R) (first : R[X]) (p : Packet R[X] h)
    (r : BootRow R[X] h) :
    (transition first p r).map (eval x) =
      transition (eval x first) (p.map (eval x)) (mapSorted (eval x) r) := by
  simp only [transition,List.map_append,Packet.eval_residuals,Less.eval_residuals,
    mapSorted,Packet.map,Link.map,List.map_ofFn,List.map_cons,List.map_nil,Function.comp_def,
    eval_mul,eval_sub,eval_add,eval_zero,eval_one]

end Uxn.ZK.Proof.Universal.AdjacentAir.Memory
