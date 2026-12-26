import ZKVM.Proof.Universal.PublicData.Count
import ZKVM.Proof.Universal.AdjacentAir.ArgumentSlots.Pack

/-! Number the public argument records in a single walk. One token
is produced for each UTF-8 byte and one token for each terminator.
A token is kept precisely when both coordinates fit the time limit. -/
namespace Uxn.ZK.Proof.Universal.PublicData
open Sources Arguments Uxn.ZK.Proof.Stream

abbrev Cursor := Nat × Nat

def step (t n : Nat) (p : Cursor) (b : Option UInt8) : Cursor × List Arguments.Packet :=
  let next := if b.isSome then (p.1,p.2+1) else (p.1+1,0)
  let one : Arguments.Packet := ⟨p.1,p.2,⟨b.getD 0,decide (min (t+1) n = p.1+1)⟩⟩
  (next,if p.1 < t ∧ p.2 < t then [one] else [])

def slice (t n i j : Nat) (bs : List UInt8) :=
  if i < t then
    ((bs ++ [0]).take (t-j)).mapIdx fun k b =>
      (⟨i,j+k,⟨b,decide (min (t+1) n = i+1)⟩⟩ : Arguments.Packet)
  else []

theorem bytes (t n i j : Nat) (bs : List UInt8) :
    walk (step t n) (i,j) (bs.map some ++ [none]) = ((i+1,0),slice t n i j bs) := by
  induction bs generalizing j with
  | nil =>
    by_cases lt : j < t
    · have eq : t-j = (t-(j+1))+1 := by omega
      simp [walk,step,slice,eq,lt]
    · simp [walk,step,slice,lt,Nat.sub_eq_zero_of_le (le_of_not_gt lt)]
  | cons b bs ih =>
    rw [List.map_cons,List.cons_append,walk]
    change ((walk (step t n) (i,j+1) _).1,
      (step t n (i,j) (some b)).2 ++ (walk (step t n) (i,j+1) _).2) = _
    rw [ih]
    by_cases lt : j < t
    · have eq : t-j = (t-(j+1))+1 := by omega
      by_cases ok : i < t
      · simp only [step,ok,lt,true_and,↓reduceIte,Option.getD_some,
          slice,List.cons_append,eq,List.take_succ_cons,List.mapIdx_cons,Nat.add_zero]
        simp [Nat.add_assoc,Nat.add_comm 1]
      · simp [step,ok,slice]
    · have low : t ≤ j := by omega
      have low' : t ≤ j+1 := by omega
      simp [step,lt,slice,Nat.sub_eq_zero_of_le low,Nat.sub_eq_zero_of_le low']

def parts (t n i : Nat) (args : List String) :=
  (args.take (t-i)).mapIdx (fun k s => slice t n (i+k) 0 s.toUTF8.data.toList)

theorem pieces (t n i : Nat) (args : List String) :
    (walk (step t n) (i,0) (events args)).2 = (parts t n i args).flatten := by
  induction args generalizing i with
  | nil => simp [parts,events,walk]
  | cons a args ih =>
    rw [events,List.flatMap_cons,walk.append,symbols,bytes]
    change slice _ _ _ _ _ ++ (walk (step t n) (i+1,0) (events args)).2 = _
    rw [ih]
    by_cases lt : i < t
    · have eq : t-i = (t-(i+1))+1 := by omega
      simp only [parts,eq,List.take_succ_cons,List.mapIdx_cons,Nat.add_zero,List.flatten_cons]
      simp [Nat.add_assoc,Nat.add_comm 1]
    · have low : t ≤ i := by omega
      have low' : t ≤ i+1 := by omega
      simp [slice,lt,parts,Nat.sub_eq_zero_of_le low,Nat.sub_eq_zero_of_le low']

theorem chunk_eq (t n i : Nat) (bytes : Array UInt8) (lt : i < t) (bound : i < n) :
    slice t n i 0 bytes.toList = chunk t i (decide (n ≤ i+1)) bytes := by
  have flag : (min (t+1) n = i+1) = (n ≤ i+1) := propext (by omega)
  simp only [slice,lt,↓reduceIte,Nat.sub_zero,Nat.zero_add,flag,chunk]
  apply List.ext_getElem
  · simp
  · intro j left right
    have len : j < bytes.size+1 := by
      simp only [List.length_ofFn] at right
      omega
    rw [List.getElem_mapIdx,List.getElem_take,List.getElem_ofFn]
    by_cases ok : j < bytes.size
    · rw [List.getElem_append_left (by simpa using ok),Array.getElem?_eq_getElem ok]
      simp
    · have eq : j = bytes.size := by omega
      subst j
      rw [List.getElem_append_right (by simp),Array.getElem?_eq_none (le_refl _)]
      simp

theorem packets (x : PublicInput) :
    (walk (step x.steps x.args.length) (0,0) (events x.args)).2 = table x := by
  rw [pieces]
  unfold table
  apply congrArg List.flatten
  simp only [parts,Nat.sub_zero,Nat.zero_add,List.size_toArray,List.getElem?_toArray]
  apply List.ext_getElem
  · simp
  · intro i le _
    simp only [List.length_mapIdx,List.length_take] at le
    simp only [List.getElem_mapIdx,List.getElem_take,List.getElem_ofFn,Fin.val_cast,
      List.getElem?_eq_getElem (lt_min_iff.mp le).2,Option.getD_some]
    exact chunk_eq _ _ _ _ (lt_min_iff.mp le).1 (lt_min_iff.mp le).2

end Uxn.ZK.Proof.Universal.PublicData
