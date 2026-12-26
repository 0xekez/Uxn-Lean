import ZKVM.Proof.Universal.Cpu.Row

/-! A wire layout is an equivalence. Reading is a collection of direct
projections, so an arbitrary ring map, in particular evaluation, commutes
with every projection. -/
namespace Uxn.ZK.Proof.Universal.Cpu
open Air Polynomial

abbrev Layout (R : Type) (n : Nat) (A : Type) := Lane R n ≃ A

namespace Layout
variable {R : Type} {m n : Nat} {A B : Type}

def word (n : Nat) : Layout R n (Lane R n) := Equiv.refl _

def scalar : Layout R 1 R where
  toFun a := a 0
  invFun x _ := x
  left_inv a := funext fun i => by rw [Fin.eq_zero i]
  right_inv _ := rfl

def split : Layout R (m+n) (Lane R m × Lane R n) where
  toFun a := (fun i => a (Fin.castAdd n i),fun j => a (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv a := by
    funext i
    dsimp only
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]
    | right j => rw [Fin.append_right]
  right_inv p := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))

def pair (a : Layout R m A) (b : Layout R n B) : Layout R (m+n) (A × B) :=
  split.trans (Equiv.prodCongr a b)

def block (m : Nat) (a : Layout R n A) : Layout R (m*n) (Fin m → A) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl R)).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ => a)

theorem bounds {d : Nat} [CommRing R] {x : Lane R[X] (m+n)} (h : Bounded d x) :
    Bounded d (split (m := m) (n := n) x).1 ∧ Bounded d (split (m := m) (n := n) x).2 :=
  ⟨fun _ => h _,fun _ => h _⟩

end Layout

open Layout
variable {R S : Type}

def Slot.layout : Layout R 34 (Slot R) :=
  (pair scalar (pair (word 17) (pair (word 8) (word 8)))).trans
    ⟨fun ⟨x,a,b,c⟩ => ⟨x,a,b,c⟩,fun p => (p.active,p.addr,p.old,p.new),fun _ => rfl,fun _ => rfl⟩

def Registers.layout : Layout R 81 (Registers R) :=
  (pair (word 16) (pair (word 8) (pair (word 8) (pair (word 16) (pair scalar (pair (word 16) (word 16))))))).trans
    ⟨fun ⟨p,x,y,v,t,n,l⟩ => ⟨p,x,y,v,t,n,l⟩,
      fun r => (r.pc,r.wsp,r.rsp,r.vector,r.named,r.name,r.length),fun _ => rfl,fun _ => rfl⟩

def Retirement.layout : Layout R 92 (Retirement R) :=
  (pair Registers.layout (pair scalar (pair scalar (pair scalar (word 8))))).trans
    ⟨fun ⟨r,b,x,y,v⟩ => ⟨r,b,x,y,v⟩,fun t => (t.state,t.brk,t.stdout,t.stderr,t.value),
      fun _ => rfl,fun _ => rfl⟩

def Row.layout : Layout R Row.width (Row R) :=
  (pair Registers.layout (pair (block 13 Slot.layout) Retirement.layout)).trans
    ⟨fun ⟨s,a,t⟩ => ⟨s,a,t⟩,fun row => (row.initial,row.slots,row.final),fun _ => rfl,fun _ => rfl⟩

def Slot.read (a : Lane R 34) : Slot R := Slot.layout a
def Row.read (a : Lane R 615) : Row R := Row.layout a

theorem Slot.read_map (g : R → S) (a : Lane R 34) : read (g ∘ a) = (read a).map g := rfl
theorem Row.read_map (g : R → S) (a : Lane R 615) : read (g ∘ a) = (read a).map g := rfl

end Uxn.ZK.Proof.Universal.Cpu
