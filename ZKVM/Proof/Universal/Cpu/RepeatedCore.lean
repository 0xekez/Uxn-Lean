import ZKVM.Proof.Universal.Cpu.Stream

/-! One logical instruction spans sixteen aligned rows. Registers,
access slots, opcode selectors, arithmetic results and the full product
are held constant within a page. Each row contributes one distinct
stage of the same multiplier. Links stop at the page boundary. -/
namespace Uxn.ZK.Proof.Universal.Cpu.Repeated
open Cpu.Air AdjacentAir AdjacentAir.Slots Geometry
variable {R : Type} {k c h : Nat}

abbrev Rows (R : Type) := Fin 16 → Lane R 1750

def cells : Cpu.Layout R 1750 (Lane R 1605 × Lane R 32 × Product.Stream.Advice R) :=
  Cpu.Layout.pair (Cpu.Layout.word 1605)
    (Cpu.Layout.pair (Cpu.Layout.word 32) Product.Stream.advice)

def primary : Lane (Fin 1750) 1605 := Fin.castAdd 145
def z : Lane (Fin 1750) 32 := Fin.natAdd 1605 ∘ Fin.castAdd 113

def row : Cpu.Row (Fin 1750) := (Body.read primary).row

def multiplier : Product.Row (Fin 1750) :=
  let q := Body.read primary
  let a := (cells (fun i => i)).2.2
  ⟨⟨q.aux.a,q.aux.alu.mul.factor,z⟩,a.stage,a.acc,a.bit,a.shifted⟩

theorem row_map [Zero R] (p : Lane R 1750) :
    row.map p = (Body.read (p ∘ primary)).row := rfl

theorem multiplier_cells [Zero R] (p : Lane R 1750) :
    multiplier.map p =
      let q := Body.read (cells p).1
      let a := (cells p).2.2
      Product.Row.mk ⟨q.aux.a,q.aux.alu.mul.factor,(cells p).2.1⟩ a.stage a.acc a.bit a.shifted := rfl

section
variable [CommRing R]

def core (p : Lane R 1750) := (Body.read (p ∘ primary)).portResiduals (p ∘ z)

def Valid (p : Rows R) : Prop :=
  Product.Valid (fun i => multiplier.map (p i)) ∧
  (∀ i : Fin 15, p i.castSucc ∘ primary = p i.succ ∘ primary) ∧
  ∀ i, Vanish (core (p i))

theorem Valid.same {p : Rows R} (ok : Valid p) (i : Fin 16) :
    p i ∘ primary = p 0 ∘ primary := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (ok.2.1 i).symm.trans ih

theorem Valid.row_eq {p : Rows R} (ok : Valid p) (i : Fin 16) :
    row.map (p i) = row.map (p 0) := by
  rw [row_map,ok.same,row_map]

def decode (p : Rows R) : Body R :=
  (Body.read (p 0 ∘ primary)).setProduct (fun i => (multiplier.map (p i)).stage)

theorem local_checks {p : Rows R} (ok : Valid p) : Vanish (decode p).residuals := by
  let v : Fin 16 → Product.Row R := fun i => multiplier.map (p i)
  have h : Product.Valid v := ok.1
  have hm : Vanish (Cpu.Air.Mul.residuals (v 0).shared.x (v 0).shared.y (Product.advice v)) := by
    apply (Product.encode_iff ..).mp
    rw [← h.decode]
    exact h
  have hx : (v 0).shared.x = (Body.read (p 0 ∘ primary)).aux.a := rfl
  have hy : (v 0).shared.y = (Body.read (p 0 ∘ primary)).aux.alu.mul.factor := rfl
  have ho := h.out_eq
  rw [hx,hy] at hm ho
  exact (Body.port_combine (Body.read (p 0 ∘ primary)) _ _ ho hm).mp (ok.2.2 0)

theorem decode_row {p : Rows R} (ok : Valid p) (i : Fin 16) :
    row.map (p i) = (decode p).row := by
  rw [ok.row_eq i,row_map]
  rfl

end

section
variable (wire : Lane (Fin k) 1750) (c h : Nat)

def kernelAt : Kernel c h k 1701 :=
  let m := Product.kernel (multiplier.map wire) c h
  let main := Port.pick (K := Scalar c h) (wire ∘ primary)
  { step := m.step.append (Body.routed (budget h) main (Port.pick (wire ∘ z)))
    entry := m.entry
    exit := m.exit
    input := m.input.append main
    output := m.output.append main }

end

theorem accept_iff (wire : Lane (Fin k) 1750) (height : 4 ≤ h)
    (b : Page h) (p : Fin 16 → Lane (Scalar c h) k) :
    (kernelAt wire c h).Accept b p ↔ Valid (fun i => p i ∘ wire) := by
  have product := Product.accept_iff (multiplier.map wire) height b p
  have eq : (fun i => (multiplier.map wire).map (p i)) =
      fun i => multiplier.map (p i ∘ wire) := rfl
  rw [eq] at product
  rw [Valid,← product]
  simp only [Kernel.Accept,kernelAt,Block.append,Port.append,Port.pick,vanish_append,
    Product.append_eq (n := 96) (m := 1605),forall_and]
  exact ⟨fun ⟨⟨a,v⟩,b,c,d,e⟩ => ⟨⟨a,b,c,d⟩,e,v⟩,
    fun ⟨⟨a,b,c,d⟩,e,v⟩ => ⟨⟨a,v⟩,b,c,d,e⟩⟩

theorem air_iffAt (wire : Lane (Fin k) 1750) (height : 4 ≤ h) (m : Matrix c h k) :
    (kernelAt wire c h).air.Valid m ↔
      ∀ b : Page h, Valid (fun i => read m (position b i) ∘ wire) := by
  rw [Kernel.valid_iff _ _ height]
  exact forall_congr' fun b => accept_iff wire height b _

end Uxn.ZK.Proof.Universal.Cpu.Repeated
