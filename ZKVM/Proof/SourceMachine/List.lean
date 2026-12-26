import ZKVM.Proof.SourceMachine.Count

/-! Linear parsing is closed under lists. The unary header pays for a
whole iteration even when the corresponding element consumes zero bits. -/
namespace Uxn.ZK.Proof.Compiler
open Routine Compute Uxn.ZK.Proof.Stream

def Parses {A : Type} (f g : A → Bits) :=
  ∃ (p : Routine Unit) (a : Nat), ∀ x, ∃ t, t + (g x).length ≤ a*((f x).length+1) ∧
    p.Reads (f x) t (g x)

theorem nat_size (n : Nat) : (Code.bits n).length = n+1 := by
  change (unary n ++ [false]).length = _
  simp

namespace Parses
variable {A B : Type} {f g : A → Bits} {p : Routine Unit} {a : Nat}

private def run (p : Routine Unit) := (scan fun _ => p.toKey).onStacks swapKey

private theorem scanned
    (h : ∀ x, ∃ t, t + (g x).length ≤ a*((f x).length+1) ∧ p.Reads (f x) t (g x))
    (xs : List A) :
    ∃ t, t + (xs.flatMap g).length ≤ 2*xs.length+3+a*((xs.flatMap f).length+xs.length) ∧
    ∀ r z i k w, (scan fun _ => p.toKey).Acts
      ⟨frame (unary xs.length) ++ k,frame (xs.flatMap f ++ r) ++ i,frame z ++ w⟩ t ()
      ⟨k,frame r ++ i,frame ((xs.flatMap g).reverse ++ z) ++ w⟩ := by
  induction xs with
  | nil =>
    refine ⟨3,by simp,?_⟩
    intro r z i k w
    exact scan_nil (fun _ => p.toKey) k (frame r ++ i) (frame z ++ w)
  | cons x xs ih =>
    obtain ⟨m,cost,first⟩ := h x
    obtain ⟨t,size,rest⟩ := ih
    refine ⟨2+m+t,?_,?_⟩
    · simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
        at cost size ⊢
      omega
    intro r z i k w
    rw [List.flatMap_cons,List.append_assoc,List.length_cons,unary_succ,List.flatMap_cons,
      List.reverse_append,List.append_assoc]
    have l := (first (xs.flatMap f ++ r) z i (frame (unary xs.length) ++ k) w).onStacks swapKey
    have b := rest r ((g x).reverse ++ z) i k w
    exact scan_bit (fun _ => p.toKey) k _ _ (b := true) (x := unary xs.length) l b

theorem list (h : Parses f g) (keep : Bool) :
    Parses (Code.listBits f)
      (fun xs => keepBits keep (Code.bits xs.length) ++ xs.flatMap g) := by
  obtain ⟨p,a,h⟩ := h
  refine ⟨(readCount keep).seq (run p),a+10,fun xs => ?_⟩
  obtain ⟨t,size,rest⟩ := scanned h xs
  refine ⟨1+(6*xs.length+4)+t,?_,?_⟩
  · have le : (keepBits keep (Code.bits xs.length)).length ≤ xs.length+1 := by
      cases keep <;> simp [keepBits,nat_size]
    simp only [Code.listBits,List.length_append,nat_size,Nat.add_mul,Nat.mul_add,Nat.mul_one]
      at size ⊢
    omega
  intro r z i k w
  rw [Code.listBits,List.append_assoc,List.reverse_append,List.append_assoc]
  exact (counted keep xs.length (xs.flatMap f ++ r) z i k w).seq ((rest r _ i k w).onStacks swapKey)

theorem copyList (h : Parses f f) : Parses (Code.listBits f) (Code.listBits f) := h.list true

theorem flat (h : Parses f g) : Parses (Code.listBits f) (fun xs => xs.flatMap g) := h.list false

theorem pull (h : Parses f g) (l : B → A) : Parses (fun x => f (l x)) (fun x => g (l x)) := by
  obtain ⟨p,a,v⟩ := h
  exact ⟨p,a,fun x => v (l x)⟩

theorem seq {s t : A → Bits} (h : Parses f g) (l : Parses s t) :
    Parses (fun x => f x ++ s x) (fun x => g x ++ t x) := by
  obtain ⟨p,a,v⟩ := h
  obtain ⟨q,b,u⟩ := l
  refine ⟨p.seq q,a+b,fun x => ?_⟩
  obtain ⟨m,hm,r⟩ := v x
  obtain ⟨n,hn,d⟩ := u x
  refine ⟨m+n,?_,r.seq d⟩
  simp only [List.length_append,Nat.add_mul,Nat.mul_add,Nat.mul_one] at hm hn ⊢
  omega

theorem emit (A : Type) (x : Bits) : Parses (fun _ : A => []) (fun _ => x) :=
  ⟨say x,_,fun _ => ⟨_,(Nat.mul_one _).symm.le,said x⟩⟩

end Parses
end Uxn.ZK.Proof.Compiler
