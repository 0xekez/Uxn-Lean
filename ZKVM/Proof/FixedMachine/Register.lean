import ZKVM.Proof.FixedMachine.Cases

/-! A register has a fixed maximum width. Its representation may
depend on the task but must determine the value without ambiguity. -/
namespace Uxn.ZK.Proof
open Compute Compiler

structure Register (A : Type) where
  put : A → Bits
  width : Nat
  short : ∀ x, (put x).length ≤ width
  inj : Function.Injective put

variable {A B I J : Type}

theorem pair_eq {x y z w : Bits} (h : pair x y = pair z w) : x = z ∧ y = w := by
  unfold pair at h
  induction x generalizing z with
  | nil => cases z <;> simp_all [frame]
  | cons b x ih =>
    cases z with
    | nil => simp [frame] at h
    | cons c z =>
      simp only [frame,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨rfl,e⟩ := h
      obtain ⟨rfl,rfl⟩ := ih e
      exact ⟨rfl,rfl⟩

def Register.pair (a : Register A) (b : Register B) : Register (A × B) where
  put x := Compiler.pair (a.put x.1) (b.put x.2)
  width := 2*a.width+1+b.width
  short x := by
    rw [pair_length]
    have := a.short x.1
    have := b.short x.2
    omega
  inj _ _ h := Prod.ext (a.inj (pair_eq h).1) (b.inj (pair_eq h).2)

def Fixed (u : Env I) (x : I → A) :=
  ∃ (s : I → Bits) (n : Nat), Computes u s ∧ (∀ i, (s i).length ≤ n) ∧
    ∀ i j, s i = s j → x i = x j

namespace Fixed
variable {u : Env I} {v : Env J} {x : I → A} {y : I → B}

theorem const (u : Env I) (a : A) : Fixed u (fun _ => a) :=
  ⟨_,0,Computes.const u [],fun _ => le_rfl,fun _ _ _ => rfl⟩

theorem get (r : Register A) (h : Computes u (fun i => r.put (x i))) : Fixed u x :=
  ⟨_,r.width,h,fun _ => r.short _,fun _ _ eq => r.inj eq⟩

theorem pull (h : Fixed u x) {g : J → I} (l : Access u v g) : Fixed v (fun j => x (g j)) := by
  obtain ⟨s,n,p,b,f⟩ := h
  exact ⟨_,n,p.pull l,fun _ => b _,fun _ _ => f _ _⟩

theorem map (h : Fixed u x) (f : A → B) : Fixed u (fun i => f (x i)) := by
  obtain ⟨s,n,p,b,r⟩ := h
  exact ⟨s,n,p,b,fun i j eq => congrArg f (r i j eq)⟩

theorem pair (h : Fixed u x) (k : Fixed u y) : Fixed u (fun i => (x i,y i)) := by
  obtain ⟨s,n,p,b,r⟩ := h
  obtain ⟨t,m,q,c,l⟩ := k
  refine ⟨_,2*n+1+m,p.pair q,?_,fun i j eq =>
    Prod.ext (r _ _ (pair_eq eq).1) (l _ _ (pair_eq eq).2)⟩
  intro i
  rw [pair_length]
  have := b i
  have := c i
  omega

theorem compute (h : Fixed u x) (f : A → Bits) : Computes u (fun i => f (x i)) := by
  obtain ⟨_,n,p,b,r⟩ := h
  exact p.fixed n b (fun i j e => congrArg f (r i j e))

theorem bit (h : Fixed u x) (f : A → Bool) : Bit u (fun i => f (x i)) :=
  h.compute (fun x => [f x])

end Fixed
end Uxn.ZK.Proof
