import ZKVM.Transparent.Prover

/-! Expand a short secret with the same public oracle. Each bit has a
distinct binary address within the declared width. The low 32 bits and
the false quotient terminator reuse the hash's output-block convention.
Frames beginning 01 differ from both Merkle (00) and Fiat–Shamir (1). -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Compute
open Proof.Stream
open Proof.Compiler

def index (tag word : Bits) := word.take 32 ++ tag ++ word.drop 32
def key (d : Nat) (tag : Bits) (j : Nat) := index tag (digits d j)
def tag (n : Nat) (seed : Bits) := [false,false,true] ++ Code.bits n ++ seed

def width (n logSteps : Nat) := 64+16*(n+logSteps+2)

def secret (n : Nat) (r : Coins) := List.ofFn fun i : Fin (3*n) => r i.val

def expand (H : Oracle) (n logSteps : Nat) (r : Coins) :=
  H ∘ key (width n logSteps) (tag n (secret n r))

theorem keys {d i j : Nat} {t : Bits} (a : i < 2^d) (b : j < 2^d)
    (eq : key d t i = key d t j) : i = j := by
  simp only [key,index,List.append_assoc] at eq
  obtain ⟨l,r⟩ := List.append_inj eq (by simp)
  have same : digits d i = digits d j := by
    rw [← List.take_append_drop 32 (digits d i),l,List.append_cancel_left r,List.take_append_drop]
  have h := congrArg Proof.Additive.Entropy.number (List.ofFn_injective same)
  rwa [Proof.Routing.number_bits a,Proof.Routing.number_bits b] at h

variable (f : Nat → Bits) (g : Proof.Oracle)

def advance : Nat → Proof.Oracle
  | 0 => g
  | j+1 => ((advance j).answer (f j) none).2

def draw (j : Nat) := ((advance f g j).answer (f j) none).1

theorem flatten (n : Nat) (r : Coins) :
    blocks (fun j : Fin n => [r j.val]) = Proof.Executable.tape r 0 n := by
  simp only [blocks,Proof.Executable.tape,Nat.zero_add]
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.singleton_append]
    exact congrArg (List.cons _) (ih (r ∘ Nat.succ))

variable {I : Type} {e : Source I} {d l : I → Nat} {t : I → Bits}

theorem scanned (g : I → Proof.Oracle) (num : Counter e d)
    (head : Proof.Stream.Produces e t) (short : Poly e.scale (fun i => (t i).length))
    (len : Proof.Stream.Produces e (fun i => unary (l i))) :
    Proof.Stream.Calls e .readOnly g
      (fun i => Proof.Executable.tape (draw (key (d i) (t i)) (g i)) 0 (l i))
      (fun i => advance (key (d i) (t i)) (g i) (l i)) := by
  obtain ⟨u,p,c⟩ := num.params
  obtain ⟨v,q,a,h⟩ := p.extend head short
  let f := fun i => key (d i) (t i)
  let state := fun i => digits (d i)
  have data : Proof.Stream.Produces e (fun i => records (List.ofFn fun _ : Fin (l i) => [])) :=
    (Proof.Sources.units len).congr fun _ => by simp
  have size : Proof.Stream.Small e.toClock l state :=
    ⟨_,num.poly,fun _ _ _ => (digits_length ..).le⟩
  have run : Proof.Stream.Calls e .readOnly g
      (fun i => pair (blocks (fun j : Fin (l i) => [draw (f i) (g i) j.val])) (state i (l i)))
      (fun i => advance (f i) (g i) (l i)) := by
    refine Proof.Stream.Calls.pass q (fun i => advance (f i) (g i)) (q.get (Digits.zero (c.pull a)))
      data (len.fits.mono fun _ => (unary_length _).ge) size (Poly.const 0) ?_
    intro J b w j access prev _
    have pos : Digits b (fun i => d (w i)) (fun i => (j i).val) := prev
    have query := ((prev.take (Count.const b 32)).append (h.pull access)).append
      (prev.drop (Count.const b 32))
    have ask := Proof.Stream.Calls.query (mode := .readOnly)
      (fun i => advance (f (w i)) (g (w i)) (j i).val) (Or.inr rfl) ((single_params b).get query)
    exact ask.map fun _ link reply => reply.pair (((single_params b).get pos.succ).pull link)
  refine run.map fun _ _ z => z.first.congr fun _ => flatten ..

end Uxn.ZK.Transparent.Expanded
