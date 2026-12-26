import ZKVM.Proof.Universal.Privacy.Round

/-!
Public parameters for the three-tree comparison. They depend on the
initial history and tape, but have no dependence on private rows.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Protocol RO
open Uxn.ZK.Proof.View (skip)

def secondAt (n c h : Nat) := step n h 0 (scalarExtra n c h)
def thirdAt (n c h : Nat) := step n h (secondAt n c h) (scalarExtra n c h)
def mixAt (n c h : Nat) := thirdAt n c h + cost n h
def extent (n c h k s : Nat) := mixAt n c h + mixBits n c h k s

def setup (n c h k s : Nat) (label : Bits) (g : Oracle) (choice : Option Bits) : Stage :=
  ⟨round n h 0 (scalarExtra n c h) label g.tape none,
   round n h (secondAt n c h) (scalarExtra n c h) [] g.tape none,
   round n h (thirdAt n c h) (mixExtra n c h k s) [] g.tape choice,
   cursor g.tape (extent n c h k s) g.table⟩

variable {n c h k l s : Nat}

structure Ready (n : Nat) (t : History) (b : Stage) (salt : Salts h) : Prop where
  base : Fresh n h t b.first (salt 0)
  aux : Fresh n h t b.second (salt 1)
  proof : Fresh n h t b.third (salt 2)
  size : ∀ id i, (salt id i).length = 3*n

abbrev Table (h : Nat) := Point h → Bits

namespace Stage
variable (b : Stage)

def baseLayer (x : Table h) := b.first.layer 0 (some ∘ x)
def auxLayer (y : Table h) := b.second.layer 1 (some ∘ y)
def proofLayer (z : Table h) := b.third.layer 2 (some ∘ z)

def baseHistory (n : Nat) (x : Table h) :=
  b.first.history n 0 [] (some ∘ x) b.state.table
def auxHistory (n : Nat) (x y : Table h) :=
  b.second.history n 1 [b.first.msg h] (some ∘ y) (b.baseHistory n x)
def proofHistory (n : Nat) (x y z : Table h) :=
  b.third.history n 2 [b.second.msg h,b.first.msg h] (some ∘ z) (b.auxHistory n x y)

theorem base_prior (n : Nat) (x : Table h) : Prior b.state.table 1 (b.baseHistory n x) :=
  (Prior.start _).next n b.first [] rfl _

theorem aux_prior (n : Nat) (x y : Table h) : Prior b.state.table 2 (b.auxHistory n x y) :=
  (b.base_prior n x).next n b.second _ rfl _

end Stage

variable (n c h k s : Nat) (label : Bits) (g : Oracle) (choice : Option Bits)
    {salt : Salts h}
    (ok : Ready n g.table (setup n c h k s label g choice) salt)

include ok in
theorem base_step (x : Table h) (enc : ∀ i, ∃ d, x i = d ++ salt 0 i) :
    let b := setup n c h k s label g choice
    send n [] (batch h 0 label (scalarExtra n c h) x) g =
      (b.baseLayer x,cursor g.tape (secondAt n c h) (b.baseHistory n x)) := by
  have eq := round_eq g.tape 0 (scalarExtra n c h) label none [] [] rfl rfl
    (Prior.start g.table) ok.base (ok.size 0) x enc (by simp)
  rw [show cursor g.tape 0 g.table = g from by
    have same : skip 0 g.tape = g.tape := funext fun i => by simp [skip]
    simp [cursor,same]] at eq
  exact eq

include ok in
theorem aux_step (x y : Table h) (enc : ∀ i, ∃ d, y i = d ++ salt 1 i) :
    let b := setup n c h k s label g choice
    send n [b.baseLayer x] (batch h 1 [] (scalarExtra n c h) y)
        (cursor g.tape (secondAt n c h) (b.baseHistory n x)) =
      (b.auxLayer y,cursor g.tape (thirdAt n c h) (b.auxHistory n x y)) := by
  intro b
  apply round_eq g.tape (secondAt n c h) (scalarExtra n c h) [] none _
    [b.first.msg h] _ rfl (b.base_prior _ _) ok.aux (ok.size 1) y enc (by simp)
  simp only [List.map_cons,List.map_nil,Stage.baseLayer,Round.common]

include ok in
theorem proof_step (x y z : Table h) (enc : ∀ i, ∃ d, z i = d ++ salt 2 i)
    (len : ∀ d, choice = some d → d.length = mixBits n c h k s) :
    let b := setup n c h k s label g choice
    issue n [b.auxLayer y,b.baseLayer x] (batch h 2 [] (mixExtra n c h k s) z) choice
        (cursor g.tape (thirdAt n c h) (b.auxHistory n x y)) =
      (b.proofLayer z,⟨b.state.tape,b.proofHistory n x y z⟩) := by
  intro b
  refine round_eq g.tape (thirdAt n c h) (mixExtra n c h k s) [] choice _
    [b.second.msg h,b.first.msg h] ?_ rfl (b.aux_prior _ _ _) ok.proof (ok.size 2) z enc len
  simp only [List.map_cons,List.map_nil,Stage.baseLayer,Stage.auxLayer,Round.common]

end Uxn.ZK.Proof.Universal.Privacy
