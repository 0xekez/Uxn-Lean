import ZKVM.Proof.Universal.Trace
import ZKVM.Proof.Universal.Boot

/-!
Every inactive slot performs a read of RAM address zero. This byte is
ordinary mutable memory. Track its latest value, even across repeated
idle slots and writes to the zero page. A prover can generate all filler
bytes with one byte of working state and a single forward pass.
-/
namespace Uxn.ZK.Proof.Universal.AdjacentAir.Padding

def idle (b : Byte) : Access := ⟨.ram 0,b,b⟩

def Matches : Option Access → Access → Prop
  | none,a => ∃ b, a = idle b
  | some a,t => a = t

abbrev Fills := List.Forall₂ Matches

private def next (b : Byte) (a : Access) : Byte := if a.addr = .ram 0 then a.new else b

def fill : Byte → List (Option Access) → List Access
  | _, [] => []
  | b, none :: xs => idle b :: fill b xs
  | b, some a :: xs => a :: fill (next b a) xs

def fillRev : Byte → List (Option Access) → List Access → List Access
  | _, [], acc => acc.reverse
  | b, none :: xs, acc => fillRev b xs (idle b :: acc)
  | b, some a :: xs, acc => fillRev (next b a) xs (a :: acc)

private theorem fillRev_eq (b : Byte) (xs : List (Option Access)) (acc : List Access) :
    fillRev b xs acc = acc.reverse ++ fill b xs := by
  induction xs generalizing b acc with
  | nil => simp [fillRev,fill]
  | cons a xs ih => cases a <;> simp [fillRev,fill,ih]

def fillFast (b : Byte) (xs : List (Option Access)) := fillRev b xs []

@[csimp] theorem fill_eq : fill = fillFast := by
  funext b xs
  simp [fillFast,fillRev_eq]

theorem fills (b : Byte) (xs : List (Option Access)) : Fills xs (fill b xs) := by
  induction xs generalizing b with
  | nil => exact .nil
  | cons a xs ih =>
    cases a with
    | none => exact .cons ⟨b,rfl⟩ (ih b)
    | some a => exact .cons rfl (ih _)

private theorem idle_write (m : Store) : (idle (m (.ram 0))).apply m = m :=
  Function.update_eq_self _ _

private theorem advance (m : Store) (a : Access) : next (m (.ram 0)) a = a.apply m (.ram 0) := by
  by_cases eq : a.addr = .ram 0
  · simp [next,Access.apply,eq]
  · rw [next,if_neg eq,Access.apply,Function.update_of_ne (Ne.symm eq)]

theorem fill_iff (m : Store) (xs : List (Option Access)) :
    Consistent m (fill (m (.ram 0)) xs) ↔ Consistent m (xs.filterMap id) := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | none =>
      rw [fill,Consistent,idle_write,List.filterMap_cons]
      exact (and_iff_right rfl).trans (ih m)
    | some a =>
      simp only [fill,Consistent,advance,ih,List.filterMap_cons,id_eq]

theorem unique {m : Store} {xs : List (Option Access)} {ys : List Access}
    (pad : Fills xs ys) (ok : Consistent m ys) : ys = fill (m (.ram 0)) xs := by
  induction pad generalizing m with
  | nil => rfl
  | @cons a b xs ys rel _ ih =>
    cases a with
    | none =>
      obtain ⟨v,rfl⟩ := rel
      rw [Consistent] at ok
      have eq : m (.ram 0) = v := ok.1
      subst v
      rw [fill,idle_write] at *
      exact congrArg (_ :: ·) (ih ok.2)
    | some a =>
      change a = b at rel
      subst b
      rw [Consistent] at ok
      rw [fill,advance,ih ok.2]

theorem sound {m : Store} {xs : List (Option Access)} {ys : List Access}
    (pad : Fills xs ys) (ok : Consistent m ys) : Consistent m (xs.filterMap id) :=
  (fill_iff m xs).mp ((unique pad ok) ▸ ok)

/-- Each real sample occupies a block of 16 consecutive time slots,
of which at most 13 are used by the CPU or host. -/
def block (r : Sample) : List (Option Access) :=
  r.accesses.map some ++ List.replicate (16-r.accesses.length) none

def Fits (x : PublicInput) (rs : List Sample) :=
  rs.length ≤ x.steps ∧ ∀ r ∈ rs, r.accesses.length ≤ 13

/-- End the public prefix on a 16-slot boundary. All remaining host
ticks including the unused suffix use their public time offsets. -/
def base (x : PublicInput) (h : Nat) := 2^h - 16*x.steps

def schedule (x : PublicInput) (h : Nat) (rs : List Sample) : List (Option Access) :=
  (boot x).map some ++ List.replicate (base x h - (x.rom.size+1)) none ++
    (rs.flatMap block ++ List.replicate (16*(x.steps-rs.length)) none)

theorem erase (x : PublicInput) (h : Nat) (rs : List Sample) :
    (schedule x h rs).filterMap id = boot x ++ traffic rs := by
  simp [schedule,block,traffic,List.filterMap_flatMap,List.filterMap_map]

theorem capacity {x : PublicInput} {h : Nat} (height : bootClockBits x ≤ h) :
    x.rom.size + 1 + 16*x.steps ≤ 2^h := by
  have lower := Nat.lt_log2_self (n := x.rom.size + 2^(x.logSteps+4))
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) height
  rw [Nat.pow_add 2 x.logSteps 4,Nat.mul_comm (2^x.logSteps)] at lower
  unfold bootClockBits at high
  rw [Nat.pow_add 2 x.logSteps 4,Nat.mul_comm (2^x.logSteps)] at high
  unfold PublicInput.steps
  omega

theorem block_length {r : Sample} (ok : r.accesses.length ≤ 13) : (block r).length = 16 := by
  simp [block]; omega

private theorem rows_length {rs : List Sample} (ok : ∀ r ∈ rs, r.accesses.length ≤ 13) :
    (rs.flatMap block).length = 16*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.flatMap_cons,List.length_append,block_length ok.1,ih ok.2,List.length_cons]
    omega

theorem length {x : PublicInput} {h : Nat} {rs : List Sample}
    (height : bootClockBits x ≤ h) (fits : Fits x rs) : (schedule x h rs).length = 2^h := by
  have := capacity height
  have bound := fits.1
  simp only [schedule,List.length_append,List.length_map,List.length_replicate,
    boot_length,rows_length fits.2,base]
  omega

theorem consistent_iff (x : PublicInput) (fits : x.rom.size ≤ 0xff00) (h : Nat) (rs : List Sample) :
    Consistent blank (fill 0 (schedule x h rs)) ↔ Consistent (initial x) (traffic rs) := by
  change Consistent blank (fill (blank (.ram 0)) _) ↔ _
  rw [fill_iff,erase,boot_iff x fits]

theorem ordered_iff (x : PublicInput) (fits : x.rom.size ≤ 0xff00) (h : Nat) (rs : List Sample) :
    Consistent (initial x) (traffic rs) ↔ ∃ xs ys,
      Fills (schedule x h rs) xs ∧ ys.Perm xs.zipIdx ∧ Chain blank none ys := by
  constructor
  · intro ok
    have good := (consistent_iff x fits h rs).mpr ok
    exact ⟨_,_,fills 0 _,sort_perm _,sort_correct.2.1 _ _ good⟩
  · rintro ⟨xs,ys,pad,perm,chain⟩
    have ok := sound pad (sort_correct.2.2 _ _ _ perm chain)
    rw [erase,boot_iff x fits] at ok
    exact ok

theorem block_at (r : Sample) (j : Fin 16) : (block r)[j.val]? = some (r.accesses[j.val]?) := by
  unfold block
  by_cases lt : j.val < r.accesses.length
  · rw [List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_eq_getElem lt]
    rfl
  · rw [List.getElem?_append_right (by simp; omega),List.length_map,List.getElem?_replicate,
      if_pos (by omega),List.getElem?_eq_none (by omega)]

private theorem blocks_at {rs : List Sample} (ok : ∀ r ∈ rs, r.accesses.length ≤ 13)
    (n : Nat) (lt : n < rs.length) (j : Fin 16) :
    (rs.flatMap block)[16*n+j.val]? = some (rs[n].accesses[j.val]?) := by
  induction rs generalizing n with
  | nil => simp at lt
  | cons r rs ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.flatMap_cons]
    cases n with
    | zero =>
      rw [List.getElem?_append_left (by rw [block_length ok.1]; omega)]
      simpa using block_at r j
    | succ n =>
      rw [List.getElem?_append_right (by rw [block_length ok.1]; omega),block_length ok.1,
        show 16*(n+1)+j.val-16 = 16*n+j.val by omega]
      exact ih ok.2 n (by simpa using lt)

theorem scheduled_at {x : PublicInput} {h : Nat} {rs : List Sample}
    (height : bootClockBits x ≤ h) (fits : Fits x rs) (n : Fin x.steps) (j : Fin 16) :
    (schedule x h rs)[base x h + (16*n.val+j.val)]? =
      some (rs[n.val]?.bind (fun r => r.accesses[j.val]?)) := by
  have cap := capacity height
  have front : ((boot x).map some ++ List.replicate (base x h - (x.rom.size+1)) none).length =
      base x h := by
    rw [List.length_append,List.length_map,boot_length,List.length_replicate,base]
    omega
  rw [schedule,List.getElem?_append_right (by rw [front]; omega),front,Nat.add_sub_cancel_left]
  by_cases inside : n.val < rs.length
  · rw [List.getElem?_append_left (by rw [rows_length fits.2]; omega),
      blocks_at fits.2 _ inside,List.getElem?_eq_getElem inside]
    rfl
  · rw [List.getElem?_append_right (by rw [rows_length fits.2]; omega),rows_length fits.2,
      List.getElem?_replicate,if_pos (by omega),List.getElem?_eq_none (by omega)]
    rfl

theorem prefix_at {x : PublicInput} {h : Nat} (rs : List Sample)
    (height : bootClockBits x ≤ h) (i : Nat) (lt : i < base x h) :
    (schedule x h rs)[i]? = some ((boot x)[i]?) := by
  have cap := capacity height
  rw [schedule,List.getElem?_append_left (by
    rw [List.length_append,List.length_map,boot_length,List.length_replicate]
    unfold base at *
    omega)]
  by_cases active : i < (boot x).length
  · rw [List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_eq_getElem active]
    rfl
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega),List.length_map,
      List.getElem?_replicate,if_pos (by rw [boot_length] at *; omega),
      List.getElem?_eq_none (by omega)]

end Uxn.ZK.Proof.Universal.AdjacentAir.Padding
