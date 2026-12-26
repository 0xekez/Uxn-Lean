import ZKVM.Proof.Universal.Cpu.Port

/-! The physical row excludes all 16 multiplication stages. Its first
615, next 281, next 272 and next 136 columns agree with the full CPU.
Operands A and B start at 1304 and 1320. The multiplicative factor
starts at 1416. The product stages enter separately. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Body
open Layout Air Polynomial
variable {R S : Type} {d : Nat}

private abbrev Front (R : Type) :=
  Row R × Select.Columns R × Stack.Columns R × Address.Columns R ×
  Lane R 16 × Lane R 16 × Lane R 16 × Lane R 16 × Lane R 16 × Lane R 16 ×
  Lane R 16 × Lane R 16 × Lane R 16

private abbrev Back (R : Type) :=
  Lane R 32 × Lane R 16 × Lane R 16 × R × Shift.Columns R 16 × Shift.Columns R 16

private def front : Layout R 1448 (Front R) :=
  pair Row.layout (pair Select.layout (pair Stack.layout (pair Address.layout
    (pair (word 16) (pair (word 16) (pair (word 16) (pair (word 16) (pair (word 16)
      (pair (word 16) (pair (word 16) (pair (word 16) (word 16))))))))))))

private def back : Layout R 157 (Back R) :=
  pair (word 32) (pair (word 16) (pair (word 16) (pair scalar (pair Alu.shift Alu.shift))))

def compact : (Lane R 1605 × Air.Mul.Columns R 16) ≃ Body R :=
  (Equiv.prodCongr (pair front back) (Equiv.refl _)).trans
  ⟨fun ⟨⟨⟨r,s,t,u,a,b,i,j,k,l,m,q,y⟩,c,h,z,f,g,e⟩,w⟩ =>
    ⟨r,⟨s,t,u,a,b,⟨i,j,k,l,m,⟨q,y,⟨w,c,h,z,f⟩⟩,g,e⟩⟩⟩,
   fun p =>
    let x := p.aux
    let a := x.alu
    let m := a.mul.aux
    (((p.row,x.select,x.stack,x.address,x.a,x.b,a.inc,a.add,a.sub,a.eq,a.both,
      a.mul.factor,a.mul.remainder),m.plus,m.cmp,m.zero,m.divideByZero,a.right,a.left),m.product),
   fun _ => rfl,fun _ => rfl⟩

def read [Zero R] (p : Lane R 1605) := compact (p,fun _ => ⟨fun _ => 0,fun _ => 0⟩)

def write (p : Body R) : Lane R 1605 := (compact.symm p).1

theorem read_setProduct [Zero R] (p : Lane R 1605) (w : Air.Mul.Columns R 16) :
    (read p).setProduct w = compact (p,w) := rfl

theorem write_read [Zero R] (p : Lane R 1605) : write (read p) = p := by
  rw [write,read,Equiv.symm_apply_apply]

theorem read_write [Zero R] (p : Body R) :
    (read (write p)).setProduct p.aux.alu.mul.aux.product = p := by
  rw [read_setProduct]
  exact compact.apply_symm_apply _

theorem read_write_row [Zero R] (p : Body R) : (read (write p)).row = p.row := by
  have h := congrArg Body.row (read_write p)
  exact h

theorem read_write_a [Zero R] (p : Body R) : (read (write p)).aux.a = p.aux.a :=
  congrArg (fun x => x.aux.a) (read_write p)

theorem read_write_factor [Zero R] (p : Body R) :
    (read (write p)).aux.alu.mul.factor = p.aux.alu.mul.factor :=
  congrArg (fun x => x.aux.alu.mul.factor) (read_write p)

theorem read_write_port [CommRing R] (p : Body R) (z : Lane R 32) :
    (read (write p)).portResiduals z = p.portResiduals z := by
  rw [← port_setProduct _ p.aux.alu.mul.aux.product,read_write]

private def selector (p : Lane R 1605) : Lane R 281 :=
  fun i => p (Fin.castAdd 157 (Fin.natAdd 615 (Fin.castAdd 552 i)))

private def shifter (p : Lane R 1605) (i : Fin 92) :=
  p (Fin.natAdd 1448 (Fin.natAdd 32 (Fin.natAdd 16 (Fin.natAdd 16 (Fin.natAdd 1 i)))))

private def right (p : Lane R 1605) : Lane R 46 :=
  fun i => shifter p (Fin.castAdd 46 i)

private def left (p : Lane R 1605) : Lane R 46 :=
  fun i => shifter p (Fin.natAdd 46 i)

theorem read_small [CommRing R] {p : Lane R[X] 1605} (h : Bounded d p) :
    (read p).row.Small d ∧ (read p).aux.Small d := by
  refine ⟨?_,Select.layout_small (p := selector p) (fun _ => h _),?_,?_,fun _ => h _,
    fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _,fun _ => h _,?_,
    Alu.shift_small (p := right p) (fun _ => h _),Alu.shift_small (p := left p) (fun _ => h _)⟩
  · exact Row.layout_small (p := fun i => p (Fin.castAdd 157 (Fin.castAdd 833 i))) (fun _ => h _)
  · exact ⟨fun _ => h _,fun _ _ => h _,fun _ _ => h _,fun _ _ => h _⟩
  · exact ⟨fun _ _ => h _,fun _ => h _⟩
  · exact ⟨fun _ => h _,fun _ => h _,fun _ => ⟨fun _ => by exact natDegree_zero.le.trans (Nat.zero_le _),
      fun _ => by exact natDegree_zero.le.trans (Nat.zero_le _)⟩,fun _ => h _,fun _ => h _,
      fun _ => h _,h _⟩

theorem read_map [Zero R] [Zero S] (g : R → S) (hg : g 0 = 0) (p : Lane R 1605) :
    read (g ∘ p) = (read p).map g := by
  let q := (read p).map g
  let f (s : Select.Columns S) (w : Air.Mul.Columns S 16)
      (r l : Shift.Columns S 16) : Body S :=
    {q with aux.select := s,aux.alu.mul.aux.product := w,aux.alu.right := r,aux.alu.left := l}
  have h : (fun _ : Fin 16 => Air.Mul.Stage.mk (fun _ => (0:S)) (fun _ => 0)) =
      Air.Mul.map g (read p).aux.alu.mul.aux.product := by
    change _ = Air.Mul.map g (fun _ => ⟨fun _ => 0,fun _ => 0⟩)
    funext i
    simp [Air.Mul.map,Air.Mul.Stage.map,Function.comp_def,hg]
  exact congrArg₂ (fun a b => a b.1 b.2)
    (congrArg₂ f (Select.layout_map g (selector p)) h)
    (congrArg₂ Prod.mk (Alu.shift_map g (right p)) (Alu.shift_map g (left p)))

end Uxn.ZK.Proof.Universal.Cpu.Body
