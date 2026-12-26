import ZKVM.Proof.Universal.Cpu.BodyDegree

/-! Split the 768 multiplication stage columns out of the local
transition. The remaining gates consume a linear 32-bit product port.
The logical CPU can supply that port from its own columns, or a separate
translated multiplication kernel can provide it on the final subrow. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial
variable {R : Type} {d : Nat}

namespace Aux

def product [CommRing R] (w : Aux R) : Lane R 32 :=
  Air.Mul.output w.a w.alu.mul.factor w.alu.mul.aux.product

def setProduct (w : Aux R) (p : Air.Mul.Columns R 16) : Aux R :=
  {w with alu.mul.aux.product := p}

def cleared [Zero R] (w : Aux R) : Aux R :=
  w.setProduct (fun _ => ⟨fun _ => 0,fun _ => 0⟩)

theorem cleared_degree [CommRing R] {w : Aux R[X]} (h : w.Small d) : w.cleared.Small d := by
  obtain ⟨s,t,u,a,b,i,j,k,l,m,⟨x,y,_,z⟩,p⟩ := h
  exact ⟨s,t,u,a,b,i,j,k,l,m,⟨x,y,fun _ => ⟨fun _ => by simp [cleared,setProduct],
    fun _ => by simp [cleared,setProduct]⟩,z⟩,p⟩

theorem eval_cleared [CommRing R] (t : R) (w : Aux R[X]) :
    w.cleared.map (eval t) = (w.map (eval t)).cleared := by
  have h : Air.Mul.map (eval t) (fun _ : Fin 16 => ⟨fun _ => 0,fun _ => 0⟩) =
      fun _ => ⟨fun _ => 0,fun _ => 0⟩ := by
    funext i
    simp [Air.Mul.map,Air.Mul.Stage.map,Function.comp_def]
  simp only [cleared,setProduct,map,Alu.Columns.map,MulDiv.Columns.map,h]

end Aux

namespace Alu
variable [CommRing R]

def portResult (a b : Lane R 16) (w : Columns R) (z : Lane R 32) (k : Kind) : Lane R 16 :=
  match k with
  | .mul => fun i => z ⟨i.val,by omega⟩
  | k => result a b w k

theorem portResult_product (u : Aux R) (k : Kind) :
    portResult u.a u.b u.cleared.alu u.product k = result u.a u.b u.alu k := by
  cases k <;> rfl

theorem portResult_degree {a b : Lane R[X] 16} {w : Columns R[X]} {z : Lane R[X] 32}
    (ha : Bounded d a) (hb : Bounded d b) (hw : Small d w) (hz : Bounded d z) (k : Kind) :
    Bounded d (portResult a b w z k) := by
  cases k with
  | mul => exact fun _ => hz _
  | _ => simp only [portResult]; exact result_degree ha hb hw _

theorem eval_portResult (t : R) (a b : Lane R[X] 16) (w : Columns R[X]) (z : Lane R[X] 32)
    (k : Kind) : eval t ∘ portResult a b w z k =
      portResult (eval t ∘ a) (eval t ∘ b) (w.map (eval t)) (eval t ∘ z) k := by
  cases k with
  | mul => rfl
  | _ => simp only [portResult,eval_result]

end Alu
end Uxn.ZK.Proof.Universal.Cpu
