import ZKVM.Proof.Universal.Producer.Peripherals.Order
import ZKVM.Proof.Duration.Decrease

/-! Stream the preceding sorted packet. At row zero copy the current
address, clock and old value and use that old value as the seed. -/
namespace Uxn.ZK.Proof.Universal.Producer.Peripherals
open Compute Uxn.ZK.Proof.Stream Geometry Arithmetic AdjacentAir Adjacent
open MemoryAir (Packet)

def seed (p : Entry) : Entry := ({p.1 with new := p.1.old},p.2)

def prior {h : Nat} (v : Fin (2^h) → Entry) (j : Fin (2^h)) :=
  if zero : j.val = 0 then seed (v j) else v ⟨j.val-1,by omega⟩

private def held {h : Nat} (v : Fin (2^h) → Entry) (t : Nat) :=
  if a : t = 0 then [] else if b : t ≤ 2^h then entry h (v ⟨t-1,by omega⟩) else []

theorem preceding {I : Type} {e : Uxn.ZK.Proof.Stream.Source I}
    {h : I → Nat} {v : (i : I) → Fin (2^h i) → Entry}
    (tab : EntryTable e v) : EntryTable e (fun i => prior (v i)) := by
  have height : Counter e h := tab.dim
  have bound := (Poly.const 69).add height.poly
  refine pass (Params.empty _) tab (fun i => held (v i)) ?_ ?_
    ⟨_,bound,fun _ _ => (entry_length ..).le⟩ ?_
  · exact (Stream.Produces.const _ []).congr fun _ => by simp [held]
  · refine ⟨_,bound,fun i t le => ?_⟩
    simp only [held,dif_pos le]
    split
    · exact Nat.zero_le _
    · exact (entry_length ..).le
  intro J a g j _ prev addr bits
  have rec' : Computes a (fun i => entry (h (g i)) (v (g i) (j i))) :=
    bits.congr fun i => congrArg (fun k => entry (h (g i)) (v (g i) k)) (index_row (j i))
  have atZero := Digits.isZero (d := h ∘ g) (n := fun i => (j i).val) addr (fun _ => (j _).isLt)
  have now := Fixed.get (x := fun i => (v (g i) (j i)).1) accessRegister rec'.first
  have start := (now.compute (fun p => accessRegister.put {p with new := p.old})).pair rec'.second
  constructor
  · refine (atZero.ite start prev).congr fun i => ?_
    change _ = entry _ (prior (v (g i)) (index (row _ (j i))))
    simp only [index_row,held,prior,decide_eq_true_eq,dif_pos (j i).isLt.le]
    by_cases eq : (j i).val = 0 <;> simp only [eq,dif_pos,if_pos] <;> rfl
  · refine rec'.congr fun i => ?_
    simp [held,(j i).isLt]

variable {c h : Nat} (p : Memory.Prepared h) (j : Fin (2^h))

theorem prior_packet :
    Memory.previous (p.rows c) j =
    Packet.honest (Scalar c h) h (prior p.ordered j) := by
  simp only [Memory.previous,Memory.prior,prior]
  split <;> rfl

theorem prior_link :
    (p.rows c j).link =
    MemoryAir.Link.honest (Scalar c h) h (prior p.ordered j) (p.ordered j) := by
  simp only [Memory.Prepared.rows,Memory.Prepared.sortedRows,BootRow.project,
    MemoryAir.Row.honest,Memory.Prepared.preceding,prior]
  by_cases eq : j.val = 0 <;> simp only [eq,dif_pos,dite_false]
  · simp [MemoryAir.Link.honest,MemoryAir.Less.honest,Cpu.Air.liftBit,seed,funext_iff]


end Uxn.ZK.Proof.Universal.Producer.Peripherals
