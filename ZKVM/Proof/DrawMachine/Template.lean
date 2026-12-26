import ZKVM.Proof.Stack.Carry

/-!
A public template intersperses literal bits with holes. The logical
tape is consumed only at holes. Framing never changes this order.
-/
namespace Uxn.ZK.Proof.Drawing
open Compiler

abbrev Plan := List (Option Bool)

def code (p : Plan) : Bits := p.flatMap fun x => [x.isSome,x.getD false]

@[simp] theorem code_length (p : Plan) : (code p).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [code] at *; omega

def need : Plan → Nat
  | [] => 0
  | none :: p => 1 + need p
  | some _ :: p => need p

def read (r : Coins) : Plan → Nat → Bits
  | [], _ => []
  | none :: p, a => r a :: read r p (a+1)
  | some b :: p, a => b :: read r p a

@[simp] theorem read_length (r : Coins) (p : Plan) (a : Nat) :
    (read r p a).length = p.length := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih => cases b <;> simp [read,ih]

def mark (p : Plan) : Plan := p.flatMap fun x => [some true,x]
def protect (p : Plan) : Plan := mark p ++ [some false]
def literal (x : Bits) : Plan := x.map some
def random (n : Nat) : Plan := List.replicate n none
def tuple (p q : Plan) := protect p ++ q

structure Fills (p : Plan) (r : Coins) (a b : Nat) (x : Bits) : Prop where
  endPos : a + need p = b
  data : read r p a = x

namespace Fills
variable {p q : Plan} {r : Coins} {a b c : Nat} {x y : Bits}

theorem append (h : Fills p r a b x) (j : Fills q r b c y) :
    Fills (p ++ q) r a c (x ++ y) := by
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := j
  induction p generalizing a with
  | nil => simp [need,read]; exact ⟨rfl,rfl⟩
  | cons z p ih =>
    cases z with
    | none =>
      have t := @ih (a+1)
      simp only [List.cons_append,need,read,← Nat.add_assoc]
      exact ⟨by rw [need,← Nat.add_assoc,t.endPos],congrArg (List.cons _) t.data⟩
    | some z =>
      simp only [List.cons_append,need,read]
      exact ⟨(@ih a).endPos,congrArg (List.cons z) (@ih a).data⟩

theorem framed (h : Fills p r a b x) : Fills (protect p) r a b (frame x) := by
  obtain ⟨rfl,rfl⟩ := h
  induction p generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons z p ih =>
    have eq : protect (z::p) = some true :: z :: protect p := rfl
    rw [eq]
    cases z with
    | none =>
      rw [need,← Nat.add_assoc]
      exact ⟨by simp only [need]; rw [← Nat.add_assoc,(@ih (a+1)).endPos],
        congrArg (fun l => true :: r a :: l) (@ih (a+1)).data⟩
    | some z => exact ⟨(@ih a).endPos,congrArg (fun l => true :: z :: l) (@ih a).data⟩

theorem pair (h : Fills p r a b x) (j : Fills q r b c y) :
    Fills (tuple p q) r a c (Compiler.pair x y) := h.framed.append j

theorem fixed (r : Coins) (a : Nat) (x : Bits) : Fills (literal x) r a a x := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih => exact ⟨ih.endPos,congrArg (List.cons b) ih.data⟩

theorem fresh (r : Coins) (a n : Nat) :
    Fills (random n) r a (a+n) (List.ofFn fun i : Fin n => r (a+i.val)) := by
  induction n generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.ofFn_succ,show random (n+1) = none :: random n from List.replicate_succ ..]
    have t := @ih (a+1)
    refine ⟨by rw [need,← Nat.add_assoc,t.endPos]; omega,?_⟩
    simp only [read,t.data,Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.add_assoc,
      Nat.add_comm 1]

end Fills
end Uxn.ZK.Proof.Drawing
