import ZKVM.Proof.Universal.Cpu.RepeatedCore

namespace Uxn.ZK.Proof.Universal.Cpu.Repeated
open Cpu.Air AdjacentAir AdjacentAir.Slots Geometry Proximity
variable {R : Type}

def pack (p : Lane R 1605) (u : Product.Row R) : Lane R 1750 :=
  cells.symm (p,u.shared.product,Product.Stream.project u)

private theorem read_primary (v : Lane R 1750) : v ∘ primary = (cells v).1 := rfl

private theorem read_z (v : Lane R 1750) : v ∘ z = (cells v).2.1 := rfl

theorem pack_primary (p : Lane R 1605) (u : Product.Row R) :
    pack p u ∘ primary = p := by
  rw [read_primary,pack,Equiv.apply_symm_apply]

theorem pack_z (p : Lane R 1605) (u : Product.Row R) :
    pack p u ∘ z = u.shared.product := by
  rw [read_z,pack,Equiv.apply_symm_apply]

theorem pack_mul [Zero R] (p : Lane R 1605) (u : Product.Row R)
    (x : (Body.read p).aux.a = u.shared.x) (y : (Body.read p).aux.alu.mul.factor = u.shared.y) :
    multiplier.map (pack p u) = u := by
  rw [multiplier_cells,pack,Equiv.apply_symm_apply]
  dsimp only
  rw [x,y]
  rfl

section
variable [CommRing R]

def encode (v : Body R) (i : Fin 16) : Lane R 1750 :=
  pack v.write (Product.encode v.aux.a v.aux.alu.mul.factor v.aux.alu.mul.aux.product i)

theorem encode_row (p : Body R) (i : Fin 16) : row.map (encode p i) = p.row := by
  rw [row_map,encode,pack_primary,Body.read_write_row]

theorem encode_valid (v : Body R) (h : Vanish v.residuals) : Valid (encode v) := by
  let w := Product.encode v.aux.a v.aux.alu.mul.factor v.aux.alu.mul.aux.product
  have eq : (fun i => multiplier.map (encode v i)) = w :=
    funext fun i => pack_mul v.write (w i) (Body.read_write_a v) (Body.read_write_factor v)
  obtain ⟨hm,hv⟩ := (Body.port_iff v).mp h
  refine ⟨eq.symm ▸ (Product.encode_iff ..).mpr hm,?_,?_⟩
  · intro i
    rw [encode,encode,pack_primary,pack_primary]
  · intro i
    rw [core,encode,pack_primary,pack_z,Body.read_write_port]
    exact hv

end

section
variable (f : Binary)

/-- Construct each row directly from its transaction and its subrow
index. Only the static opcode template and old access bytes are needed. -/
def honest (r : Regs) (xs : List Access) (t : Retire) : Rows f.K :=
  let (x,y) := Stream.factors r (window xs)
  let main := (Body.honest f r xs t).write
  fun i => pack main (Product.honest f x y i)

private theorem mul_honest_eq (r : Regs) (xs : List Access) (t : Retire) :
    let p := Body.honest f r xs t
    let (x,y) := Stream.factors r (window xs)
    Product.honest f x y = Product.encode p.aux.a p.aux.alu.mul.factor p.aux.alu.mul.aux.product := by
  have eq (x y : Word) (d : Bool) :
      Product.encode (bits f.K x) (bits f.K (if d then y/x else y))
        (Cpu.Air.Mul.honest f x (if d then y/x else y)) =
      Product.encode (bits f.K x) (MulDiv.honest f d x y).factor
        (MulDiv.honest f d x y).aux.product := by
    cases d <;> rfl
  simp only [Stream.factors,Product.honest_eq]
  exact eq _ _ _

theorem honest_eq (r : Regs) (xs : List Access) (t : Retire) :
    honest f r xs t = encode (Body.honest f r xs t) := by
  have e := mul_honest_eq f r xs t
  dsimp only [Stream.factors] at e
  simp only [honest,Stream.factors,e]
  rfl

theorem honest_row (r : Regs) (xs : List Access) (t : Retire) (i : Fin 16) :
    row.map (honest f r xs t i) = Row.encode f.K r xs t := by
  rw [honest_eq,encode_row]
  rfl

theorem complete (r : Regs) (xs : List Access) (t : Retire)
    (h : Bus.Matches (cpu r) xs t) : Valid (honest f r xs t) := by
  rw [honest_eq]
  exact encode_valid _ (Body.complete f _ _ _ h)

def dummy : Rows f.K := encode (Body.dummy f)

theorem dummy_valid : Valid (dummy f) := encode_valid _ (Body.dummy_valid f)

theorem sound (p : Rows f.K) (ok : Valid p) :
    ∃ r xs t, (∀ i, row.map (p i) = Row.encode f.K r xs t) ∧ Bus.Matches (cpu r) xs t ∧
      xs.length ≤ 13 ∧ t.writes.length ≤ 1 := by
  obtain ⟨r,xs,t,e,h,b⟩ := Body.sound f (decode p) (local_checks ok)
  exact ⟨r,xs,t,fun i => (decode_row ok i).trans e,h,b⟩

end

end Uxn.ZK.Proof.Universal.Cpu.Repeated
