import ZKVM.Proof.Executable.Reservoir
import ZKVM.Proof.SourceMachine.Producers

/-!
Only the initial pass needs an executable tick count. It keeps the
unary security and logSteps fields, skips the ROM and arguments, and
retains a separate copy of the full input for the proof computation.
-/
namespace Uxn.ZK.Proof.Executable.Header
open Compiler Compiler.Routine Compute Sources Uxn.ZK.Proof.Stream Code

variable {A B : Type} {f : A → Bits} {t : A → Nat}

def Skips (f : A → Bits) (t : A → Nat) :=
  ∃ (p : Routine Unit) (a : Nat), ∀ x, t x ≤ a*((f x).length+1) ∧ p.Reads (f x) (t x) []

def bodyTime (t : A → Nat) : List A → Nat
  | [] => 3
  | x :: xs => 2 + t x + bodyTime t xs

def listTime (t : A → Nat) (xs : List A) := 1+(6*xs.length+4)+bodyTime t xs

theorem Skips.list (h : Skips f t) : Skips (listBits f) (listTime t) := by
  obtain ⟨p,a,h⟩ := h
  let loop := scan fun _ => p.toKey
  have body (xs : List A) :
      bodyTime t xs ≤ 2*xs.length+3+a*((xs.flatMap f).length+xs.length) ∧
      ∀ r z i k w, loop.Acts
        ⟨frame (unary xs.length) ++ k,frame (xs.flatMap f ++ r) ++ i,frame z ++ w⟩
        (bodyTime t xs) () ⟨k,frame r ++ i,frame z ++ w⟩ := by
    induction xs with
    | nil => exact ⟨by simp [bodyTime],fun _ _ _ _ _ => scan_nil _ _ _ _⟩
    | cons x xs ih =>
      obtain ⟨cost,first⟩ := h x
      obtain ⟨size,rest⟩ := ih
      constructor
      · simp only [bodyTime,List.flatMap_cons,List.length_append,List.length_cons,
          Nat.mul_add,Nat.mul_one] at cost size ⊢
        omega
      intro r z i k w
      rw [List.flatMap_cons,List.append_assoc,List.length_cons,unary_succ]
      have l := (first (xs.flatMap f ++ r) z i (frame (unary xs.length) ++ k) w).onStacks swapKey
      exact scan_bit (fun _ => p.toKey) k _ _ (b := true) (x := unary xs.length) l (rest r z i k w)
  refine ⟨(readCount false).seq (loop.onStacks swapKey),a+10,fun xs => ?_⟩
  obtain ⟨size,rest⟩ := body xs
  constructor
  · simp only [listTime,listBits,List.length_append,nat_size,Nat.add_mul,Nat.mul_add,Nat.mul_one]
      at size ⊢
    omega
  intro r z i k w
  rw [listBits,List.append_assoc]
  exact (counted false xs.length (xs.flatMap f ++ r) z i k w).seq
    ((rest r z i k w).onStacks swapKey)

theorem Skips.pull (h : Skips f t) (g : B → A) :
    Skips (fun x => f (g x)) (fun x => t (g x)) := by
  obtain ⟨p,a,h⟩ := h
  exact ⟨p,a,fun x => h (g x)⟩

def arrayTime (x : ByteArray) := 33*x.size+8

theorem array : Skips (fun x : ByteArray => bits x) arrayTime := by
  have byte : Skips octet (fun _ => 25) := by
    refine ⟨Routine.field (fun _ => []) 8,25,fun x => ⟨by simp,?_⟩⟩
    have a := readField (fun _ => []) (octet x)
    have empty (xs : Bits) : xs.flatMap (fun _ => ([] : Bits)) = [] := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [empty,octet_size] at a
    exact a
  have cost (xs : Stdin) : bodyTime (fun _ => 25) xs = 27*xs.length+3 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [bodyTime,ih,List.length_cons]; omega
  have eq : arrayTime = fun x => listTime (fun _ => 25) x.data.toList := by
    funext x
    simp only [arrayTime,listTime,cost,Array.length_toList,ByteArray.size]
    omega
  rw [eq]
  exact byte.list.pull (fun x : ByteArray => x.data.toList)

def naturalTime (n : Nat) := 1+(6*n+4)+(3*n+3)

theorem natural (n : Nat) :
    ((readCount true).seq erase.toKey).Reads (bits n) (naturalTime n) (bits n) := by
  intro r z i k w
  have h := (erased k (frame r ++ i) (frame ((bits n).reverse ++ z) ++ w) (unary n)).key
  rw [unary_length] at h
  exact (counted true n r z i k w).seq h

def ticket (n : Nat) (x : PublicInput) := bits n ++ bits x.logSteps

@[simp] theorem ticket_length (n : Nat) (x : PublicInput) :
    (ticket n x).length = n+x.logSteps+2 := by
  rw [ticket,List.length_append,nat_size,nat_size]
  omega

def parseTime (n : Nat) (x : PublicInput) :=
  naturalTime n + (arrayTime x.rom + listTime (fun s : String => arrayTime s.toUTF8) x.args +
    naturalTime x.logSteps)

theorem parser : ∃ (p : Routine Unit) (a : Nat), ∀ n x,
    parseTime n x ≤ a*((bits (n,x)).length+1) ∧
    p.Reads (bits (n,x)) (parseTime n x) (ticket n x) := by
  obtain ⟨p,a,h⟩ := array
  obtain ⟨q,b,l⟩ := (array.pull String.toUTF8).list
  let num := (readCount true).seq erase.toKey
  refine ⟨num.seq ((p.seq q).seq num),a+b+9,fun n x => ?_⟩
  obtain ⟨rom,read⟩ := h x.rom
  obtain ⟨args,more⟩ := l x.args
  refine ⟨?_,(natural n).seq ((read.seq more).seq (natural x.logSteps))⟩
  change _ ≤ _ * ((bits n ++ ((bits x.rom ++ listBits (fun s : String => bits s.toUTF8) x.args) ++ bits x.logSteps)).length+1)
  simp only [parseTime,naturalTime,List.length_append,nat_size,Nat.add_mul,
    Nat.mul_add,Nat.mul_one] at rom args ⊢
  omega

end Uxn.ZK.Proof.Executable.Header
