import ZKVM.Proof.Universal.MemoryAir.Pack

/-! Each product update is quadratic in the previous cell and packet bits.
A zero factor is handled by the same recurrence. -/
namespace Uxn.ZK.Proof.Universal.MemoryAir
open Cpu.Air Polynomial Proximity
variable {R : Type} {h d : Nat}

def update [CommRing R] (b : Lane R (33+h)) (z : R) (p : Packet R h) (prev next : R) : R :=
  next - prev * (z - linear b p)

theorem update_degree [CommRing R] (b : Lane R (33+h)) (z : R)
    {p : Packet R[X] h} {prev next : R[X]} (hp : p.Small d)
    (before : prev.natDegree ≤ d) (after : next.natDegree ≤ d) :
    (update (C ∘ b) (C z) p prev next).natDegree ≤ d+d :=
  degree_sub (after.trans (Nat.le_add_right ..))
    (natDegree_mul_le.trans (Nat.add_le_add before (degree_sub (by simp) (linear_degree b hp))))

theorem eval_update [CommRing R] (t : R) (b : Lane R (33+h)) (z : R)
    (p : Packet R[X] h) (prev next : R[X]) :
    eval t (update (C ∘ b) (C z) p prev next) =
      update b z (p.map (eval t)) (eval t prev) (eval t next) := by
  simp only [update,eval_sub,eval_mul,eval_C,eval_linear]

theorem encoded (f : Binary) {es : List Entry} (bound : ∀ e ∈ es, e.2 < 2^h) :
    (es.map (Packet.honest f.K h)).map (linear (basis f (33+h))) =
      es.map (MemoryPackets.encode f) := by
  rw [List.map_map]
  exact List.map_congr_left fun e mem => linear_correct f e (bound e mem)

end Uxn.ZK.Proof.Universal.MemoryAir
