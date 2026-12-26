import ZKVM.Proof.Universal.Cpu.AluDegree
import ZKVM.Proof.Universal.Cpu.TreeLayout

namespace Uxn.ZK.Proof.Universal.Cpu.Alu
open Air Layout Polynomial
variable {R S : Type} {d : Nat}

def stage : Layout R 48 (Air.Mul.Stage R 16) :=
  (pair (word 16) (word 32)).trans
    ⟨fun ⟨x,y⟩ => ⟨x,y⟩,fun w => (w.term,w.carry),fun _ => rfl,fun _ => rfl⟩

def shift : Layout R 46 (Shift.Columns R 16) :=
  (pair (Air.Tree.layout 4) (word 16)).trans
    ⟨fun ⟨x,y⟩ => ⟨x,y⟩,fun w => (w.selectors,w.output),fun _ => rfl,fun _ => rfl⟩

theorem shift_small [CommRing R] {p : Lane R[X] 46} (h : Bounded d p) :
    Shift.Small d (shift p) :=
  ⟨Air.Tree.layout_degree (n := 4) (p := fun i => p (Fin.castAdd 16 i)) (fun _ => h _),
    fun _ => h _⟩

theorem shift_map (g : R → S) (p : Lane R 46) :
    shift (g ∘ p) = (shift p).map g :=
  congrArg₂ Shift.Columns.mk (Air.Tree.layout_map g 4 (fun i => p (Fin.castAdd 16 i))) rfl

end Uxn.ZK.Proof.Universal.Cpu.Alu
