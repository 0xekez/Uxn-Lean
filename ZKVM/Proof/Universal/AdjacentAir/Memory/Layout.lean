import ZKVM.Proof.Universal.AdjacentAir.Memory.Transition

/-! Compile all memory constraints on one matrix with four auxiliary
columns. The only interface to the processor is the raw CPU slot. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Memory
open Geometry Cpu.Air MemoryAir Polynomial
variable {c h : Nat}

abbrev Full (c h : Nat) := Matrix c h (width h+4)

def orderBlock (c h : Nat) : Block (Scalar c h) (width h+4) (budget h) 2 where
  run x r := transition (Adjacent.first c h x) (cells r).prev (cells r).sorted
  count := 97+2*h
  bounded _ _ := (transition_length ..).le
  degree p low := by
    obtain ⟨first,small,ev⟩ := Adjacent.first_poly c h
    have enough : first.natDegree ≤ budget h := by unfold budget; omega
    have bound (q : Packet (Fin (width h+4)) h) : (q.map p).Small (budget h) :=
      ⟨fun _ => low _,fun _ => low _,fun _ => low _,fun _ => low _⟩
    have prev : (cells p).prev.Small (budget h) := bound (columns h).prev
    have sorted : (cells p).sorted.expand.Small (budget h) :=
      BootRow.small (bound (columns h).sorted.packet)
        (fun i => low ((columns h).sorted.range i))
        ⟨fun i => low ((columns h).sorted.link.address i),
         fun i => low ((columns h).sorted.link.time i)⟩
    refine ⟨transition first (cells p).prev (cells p).sorted,?_,?_⟩
    · rw [two_mul]
      exact transition_degree enough prev sorted
    · intro x
      rw [ev,transition_eval]
      rfl

def initialBlock (c h : Nat) : Block (Scalar c h) (width h+4) (budget h) 1 where
  run _ r := List.ofFn (cells r).sorted.packet.old
  count := 8
  bounded _ _ := List.length_ofFn.le
  degree p low := by
    refine ⟨List.ofFn (cells p).sorted.packet.old,?_,?_⟩
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      rw [one_mul]
      exact low ((columns h).sorted.packet.old i)
    · intro x
      rw [List.map_ofFn]
      rfl

def primary (c h : Nat) : Layout c h (width h+4) (33+h) where
  body := ((adapter h).block c).append (orderBlock c h)
  entry := initialBlock c h
  exit := Block.empty
  input := Port.pick ((packet _ h).symm (columns h).prev)
  output := Port.pick ((packet _ h).symm (columns h).sorted.packet)

def layout (c h : Nat) (z : Scalar c h) : Layout c h (width h+4) (33+h+2) :=
  (primary c h).combine (Scan.layout (streams h) c h z)

theorem count (c h : Nat) (z : Scalar c h) : (layout c h z).air.count = 159+3*h := by
  change max (49+h+(97+2*h)+2+(8+2)+(0+1)) (33+h+2) = _
  omega

def data (m : Full c h) (n : Fin (2^h)) := cells (read m n)

def Ready (m : Full c h) : Prop :=
  (∀ n, Vanish (((adapter h).block c).run (point c h n) (read m n))) ∧
  (∀ n, Vanish (transition (if n = Adjacent.start h then 1 else 0)
    (data m n).prev (data m n).sorted)) ∧
  Vanish (List.ofFn (data m (Adjacent.start h)).sorted.packet.old) ∧
  ∀ (i : Fin (2^h)) (next : i.val+1 < 2^h),
    (data m i).sorted.packet = (data m ⟨i.val+1,next⟩).prev

private theorem port_eq (p q : Lane (Scalar c h) (width h+4)) :
    (primary c h).output.run p = (primary c h).input.run q ↔
      (cells p).sorted.packet = (cells q).prev := by
  have lhs : (primary c h).output.run p = (packet (Scalar c h) h).symm (cells p).sorted.packet :=
    (packet_map (columns h).sorted.packet p).symm
  have rhs : (primary c h).input.run q = (packet (Scalar c h) h).symm (cells q).prev :=
    (packet_map (columns h).prev q).symm
  rw [lhs,rhs,Equiv.apply_eq_iff_eq]

theorem primary_valid (m : Full c h) : (primary c h).air.Valid m ↔ Ready m := by
  rw [Layout.valid_iff,Layout.Sequential]
  simp only [port_eq]
  simp only [primary,Block.append,vanish_append,forall_and,orderBlock,initialBlock,
    point,Adjacent.first_point,Block.empty,Ready,data]
  exact ⟨fun ⟨⟨adapt,check⟩,init,_,join⟩ => ⟨adapt,check,init,join⟩,
    fun ⟨adapt,check,init,join⟩ => ⟨⟨adapt,check⟩,init,by simp [Vanish],join⟩⟩

theorem valid_iff (m : Full c h) (z : Scalar c h) :
    (layout c h z).air.Valid m ↔ Ready m ∧ (Scan.layout (streams h) c h z).air.Valid m := by
  rw [layout,Layout.combine_valid,primary_valid]

end Uxn.ZK.Proof.Universal.AdjacentAir.Memory
