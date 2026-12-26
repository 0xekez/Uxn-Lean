import ZKVM.Proof.Universal.Cpu.Address

namespace Uxn.ZK.Proof.Universal.Cpu.Address
open Air Polynomial Lanes
variable {R S : Type} {d : Nat}

def Small [CommRing R] (d : Nat) (w : Columns R[X]) :=
  (∀ i, Bounded d (w.carry i)) ∧ Bounded d w.byte

theorem layout_map (g : R → S) (p : Lane R 136) : layout (g ∘ p) = (layout p).map g := rfl

theorem layout_small [CommRing R] {p : Lane R[X] 136} (h : Bounded d p) : Small d (layout p) :=
  ⟨fun _ _ => h _,fun _ => h _⟩

section
variable [CommRing R] {pc : Lane R[X] 16} {b : Tests.Bytes R[X]} {w : Columns R[X]}

theorem args_degree (hp : Bounded d pc) (hb : ∀ i, Bounded d (b i)) (hw : Small d w) (i : Fin 8) :
    Bounded d (args pc b w i).1 ∧ Bounded d (args pc b w i).2 := by
  have z : (0:R[X]).natDegree ≤ d := by simp
  have sign : Bounded d (signed (b 1)) := cat_degree (fun _ => hb 1 7) (hb 1)
  have pc1 := Add.output_degree hp (bits_degree (1:Word)) z (hw.1 0)
  have pc3 := Add.output_degree hp (bits_degree (3:Word)) z (hw.1 2)
  fin_cases i
  · exact ⟨hp,bits_degree _⟩
  · exact ⟨hp,bits_degree _⟩
  · exact ⟨hp,bits_degree _⟩
  · exact ⟨pc1,sign⟩
  · exact ⟨Add.output_degree pc1 sign z (hw.1 3),bits_degree _⟩
  · exact ⟨cat_degree (hb 2) (hb 1),bits_degree _⟩
  · exact ⟨pc3,cat_degree (hb 1) (hb 2)⟩
  · exact ⟨pc3,cat_degree (hb 2) (hb 3)⟩

theorem degree (hp : Bounded d pc) (hb : ∀ i, Bounded d (b i)) (hw : Small d w) :
    Quadratic d (residuals pc b w) := by
  rw [residuals,quadratic_append]
  refine ⟨Add.degree (hb 1) (bits_degree _) (by simp) hw.2,?_⟩
  intro x hx
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp hx
  obtain ⟨l,r⟩ := args_degree hp hb hw i
  exact Add.degree l r (by simp) (hw.1 i) _ m

theorem value_degree (hp : Bounded d pc) (hb : ∀ i, Bounded d (b i)) (hw : Small d w) (i : Fin 8) :
    Bounded d (value pc b w i) := by
  obtain ⟨l,r⟩ := args_degree hp hb hw i
  exact Add.output_degree l r (by simp) (hw.1 i)

theorem next_degree (hb : ∀ i, Bounded d (b i)) (hw : Small d w) : Bounded d (next b w) :=
  Add.output_degree (hb 1) (bits_degree _) (by simp) hw.2

variable (t : R) (pc : Lane R[X] 16) (b : Tests.Bytes R[X]) (w : Columns R[X])

theorem eval_args (i : Fin 8) :
    (eval t ∘ (args pc b w i).1,eval t ∘ (args pc b w i).2) =
      args (eval t ∘ pc) (fun j => eval t ∘ b j) (w.map (eval t)) i := by
  have h (x y : Lane R[X] 8) : eval t ∘ (cat x y : Lane R[X] 16) = cat (eval t ∘ x) (eval t ∘ y) :=
    map_cat (eval t) x y
  fin_cases i <;> simp only [args,Add.eval_output,eval_bits,h,signed,eval_zero] <;> try rfl

theorem eval_value (i : Fin 8) :
    eval t ∘ value pc b w i =
      value (eval t ∘ pc) (fun j => eval t ∘ b j) (w.map (eval t)) i := by
  simp only [value,Add.eval_output,eval_zero,← eval_args]
  rfl

theorem eval_next :
    eval t ∘ next b w = next (fun j => eval t ∘ b j) (w.map (eval t)) := by
  rw [next,Add.eval_output,eval_bits,eval_zero]
  rfl

theorem eval_residuals :
    (residuals pc b w).map (eval t) =
      residuals (eval t ∘ pc) (fun j => eval t ∘ b j) (w.map (eval t)) := by
  simp only [residuals,List.map_append,List.map_flatMap,Add.eval_residuals,
    eval_bits,eval_zero,← eval_args]
  rfl

end
end Uxn.ZK.Proof.Universal.Cpu.Address
