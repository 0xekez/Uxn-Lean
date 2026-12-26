import ZKVM.Proof.SignalMachine.Index

/-! Attach addresses to a possibly short list. Append a full grid of
dummy rows, then use one overflow bit to keep the first grid only. -/
namespace Uxn.ZK.Proof.Batch
open Compute Compiler Uxn.ZK.Proof.Stream Proximity Additive.Entropy

def pad (d : Nat) (xs : List Bits) (blank : Bits) :=
  fun x : VectorBits d => xs[number x]?.getD blank

section
variable (d : Nat) (xs : List Bits) (blank : Bits)

def padded (j : Fin (2^d+xs.length)) := xs[j.val]?.getD blank

theorem padded_eq :
    List.ofFn (padded d xs blank) = xs ++ List.replicate (2^d) blank := by
  apply List.ext_getElem
  · simp [Nat.add_comm]
  intro j h k
  simp only [List.getElem_ofFn,padded]
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt,List.getElem?_eq_getElem lt]
    rfl
  · rw [List.getElem_append_right (le_of_not_gt lt),List.getElem?_eq_none (le_of_not_gt lt),
      List.getElem_replicate]
    rfl

def send (j : Fin (2^d+xs.length)) :=
  if j.val < 2^d then frame (pair (digits d j.val) (padded d xs blank j)) else []

theorem addressed : blocks (send d xs blank) = encode (pad d xs blank) := by
  have nil : (fun i : Fin xs.length => send d xs blank (Fin.natAdd (2^d) i)) =
      fun _ => [] := funext fun i => by simp [send]
  rw [blocks,List.ofFn_add,nil,List.flatten_append]
  have endNil (k : Nat) : (List.ofFn (fun _ : Fin k => ([] : Bits))).flatten = [] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.ofFn_succ,List.flatten_cons,List.nil_append,ih]
  rw [endNil,List.append_nil,encode,pack,order,List.flatMap_def,List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  simp [send,j.isLt,padded,record,pad,Routing.number_bits j.isLt,digits]

end

variable {I : Type} {e : Source I} {u : Env I} {d : I → Nat}
  {xs : I → List Bits} {filler : I → Bits}

private theorem dummy (params : Params e u) (num : Count u d)
    (rows : Fits e.toClock (fun i => 2^d i)) (v : Computes u filler) :
    Stream.Produces e (fun i => records (List.replicate (2^d i) (filler i))) := by
  have h := (Table.empty (params.counter num) rows).emit (w := fun i _ => frame (filler i)) params
    (fun _ _ l _ _ => framed (v.pull l))
  exact h.congr fun i => by
    simp [records,List.flatMap_def,List.map_const',List.map_replicate]

theorem Table.pad (params : Params e u) (num : Count u d)
    (rows : Fits e.toClock (fun i => 2^d i)) (v : Computes u filler)
    (input : Stream.Produces e (fun i => records (xs i)))
    (len : ∀ i, (xs i).length ≤ 2^d i)
    (short : Narrow e.toClock xs (fun _ => id)) :
    Table e (fun i => Batch.pad (d i) (xs i) (filler i)) := by
  let n := fun i => 2^d i+(xs i).length
  let f := fun i => padded (d i) (xs i) (filler i)
  let y := fun i => send (d i) (xs i) (filler i)
  let state := fun i t => digits (d i+1) t
  have data : Stream.Produces e (fun i => records (List.ofFn (f i))) := by
    refine (input.append (dummy params num rows v)).congr fun i => ?_
    simp only [f,padded_eq,records,List.flatMap_append]
  obtain ⟨k,b,le⟩ := short
  have size := b.add (params.size v.small)
  have bound (i : I) (j : Nat) : ((xs i)[j]?.getD (filler i)).length ≤ k i+(filler i).length := by
    cases eq : (xs i)[j]? with
    | none => exact Nat.le_add_left _ _
    | some t => exact (le i t (List.mem_of_getElem? eq)).trans (Nat.le_add_right _ _)
  have stateSize : Small e.toClock n state :=
    ⟨_,params.size num.succ.bound,fun i _ _ => (digits_length ..).le⟩
  have narrow : PerRow e.toClock n (fun i j => (f i j).length) :=
    (size.map Sigma.fst).mono fun j => bound _ _
  have work : Stream.Produces e (fun i => pair (blocks (y i)) (state i (n i))) := by
    refine Stream.Produces.pass params.data params.scale (params.get (Digits.zero num.succ)) data
      (rows.add (rows.mono len)) stateSize narrow ?_
    intro J z g j keys prev word
    have pos : Digits z (fun x => d (g x)+1) (fun x => (j x).val) := prev
    have dim := num.pull keys
    have test := pos.below dim (fun x => by
      have h := (j x).isLt
      have k := len (g x)
      simp only [Nat.pow_succ] at h ⊢
      omega)
    have record := framed ((pos.low dim).pair word)
    refine ((test.ite record (Computes.const _ [])).pair pos.succ).congr fun i => ?_
    simp only [y,send,decide_eq_true_eq,state,f]
  exact ⟨params.counter num,⟨_,size,fun i x => bound i _⟩,work.first.congr (fun _ => addressed ..)⟩

end Uxn.ZK.Proof.Batch
