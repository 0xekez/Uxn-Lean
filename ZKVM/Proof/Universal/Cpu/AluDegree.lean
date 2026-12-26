import ZKVM.Proof.Universal.Cpu.Alu

namespace Uxn.ZK.Proof.Universal.Cpu.Alu
open Air Polynomial
variable {R : Type} {d : Nat}

def Columns.map {S : Type} (g : R → S) (w : Columns R) : Columns S :=
  ⟨g ∘ w.inc,g ∘ w.add,g ∘ w.sub,g ∘ w.eq,g ∘ w.both,w.mul.map g,w.right.map g,w.left.map g⟩

def Small [CommRing R] (d : Nat) (w : Columns R[X]) :=
  Bounded d w.inc ∧ Bounded d w.add ∧ Bounded d w.sub ∧ Bounded d w.eq ∧
  Bounded d w.both ∧ MulDiv.Small d w.mul ∧ Shift.Small d w.right ∧ Shift.Small d w.left

private theorem constant [CommRing R] {n : Nat} (x : BitVec n) : Bounded d (bits R[X] x) := by
  intro i
  unfold bits liftBit
  split <;> simp

theorem result_degree [CommRing R] {a b : Lane R[X] 16} {w : Columns R[X]}
    (ha : Bounded d a) (hb : Bounded d b) (hw : Small d w) (k : Kind) :
    Bounded d (result a b w k) := by
  obtain ⟨hi,hp,hm,he,hand,hmd,hr,hl⟩ := hw
  have one : (1:R[X]).natDegree ≤ d := by simp
  have compl : Bounded d (complement a) := fun i => degree_sub one (ha i)
  have bit {x : R[X]} (h : x.natDegree ≤ d) : Bounded d (flag x) := by
    intro i
    unfold flag
    split
    · exact h
    · simp
  cases k with
  | inc => exact Add.output_degree ha (constant _) (by simp) hi
  | equ => exact bit (he _)
  | neq => exact bit (degree_sub one (he _))
  | gth => exact bit (degree_sub (hm _) (he _))
  | lth => exact bit (degree_sub one (hm _))
  | add => exact Add.output_degree ha hb (by simp) hp
  | sub => exact Add.output_degree hb compl one hm
  | mul => exact fun _ => (Air.Mul.degree ha hmd.1 hmd.2.2.1).2 _
  | div => exact hmd.1
  | and => exact hand
  | ora => exact fun i => degree_add (degree_add (ha i) (hb i)) (hand i)
  | eor => exact fun i => degree_add (ha i) (hb i)
  | sft => exact hl.2

theorem eval_result [CommRing R] (t : R) (a b : Lane R[X] 16) (w : Columns R[X]) (k : Kind) :
    eval t ∘ result a b w k = result (eval t ∘ a) (eval t ∘ b) (w.map (eval t)) k := by
  have con : eval t ∘ bits R[X] 1#16 = bits R 1#16 := by
    funext i
    simp [bits,liftBit,apply_ite (eval t)]
  have comp : eval t ∘ complement a = complement (eval t ∘ a) := by
    funext i
    simp [complement]
  have p : eval t ∘ Air.Mul.output a w.mul.factor w.mul.aux.product =
      Air.Mul.output (eval t ∘ a) (eval t ∘ w.mul.factor) (Air.Mul.map (eval t) w.mul.aux.product) :=
    congrArg Prod.snd (Air.Mul.eval_stages t a w.mul.factor w.mul.aux.product 16)
  cases k with
  | inc | add | sub =>
    simp only [result,Columns.map,Add.eval_output,con,comp,eval_zero,eval_one]
  | mul => exact funext fun i => congrFun p ⟨i.val,by omega⟩
  | and | sft | div => rfl
  | _ =>
    funext i
    simp [result,flag,Columns.map,apply_ite (eval t)]

end Uxn.ZK.Proof.Universal.Cpu.Alu
