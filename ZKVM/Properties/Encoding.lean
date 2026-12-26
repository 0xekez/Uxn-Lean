import ZKVM.Receipt

namespace Uxn.ZK

open Code (bits wordBits listBits writeBits)
open Receipt

/-! ## Decoding receipts -/

theorem readReceipt_sound {bs : Bits} {r : Receipt} (h : readReceipt bs = some r) :
    bits r = bs := by
  unfold readReceipt at h
  split at h <;> simp at h
  exact h.2 ▸ h.1

private theorem readLength_bits (n : Nat) (tail : Bits) :
    readLength.run (bits n ++ tail) = some (n, tail) := by
  suffices ∀ i, readLength.go i (List.replicate n true ++ false :: tail) =
      some (i + n, tail) by
    change readLength.go 0 ((List.replicate n true ++ [false]) ++ tail) = _
    simpa using this 0
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    simp only [List.replicate_succ, List.cons_append, readLength.go]
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

private def readDigit (i acc : Nat) : Parser (ForInStep Nat) := do
  if ← readBit then return .yield (acc + 2 ^ i)
  else return .yield acc

private theorem readBit_cons (b : Bool) (tail : Bits) :
    readBit.run (b :: tail) = some (b, tail) := rfl

private theorem readDigit_bits (x i : Nat) (tail : Bits) :
    (readDigit i (x % 2^i)).run (x.testBit i :: tail) =
      some (.yield (x % 2^(i+1)), tail) := by
  rcases Nat.mod_two_eq_zero_or_one (x / 2^i) with h | h <;>
    simp [readDigit, StateT.run_bind, readBit_cons, Nat.testBit_eq_decide_div_mod_eq,
      Nat.mod_pow_succ, h]

private theorem readDigits_bits (x i n : Nat) (tail : Bits) :
    (forIn (List.range' i n) (x % 2^i) readDigit).run
      ((List.range' i n).map x.testBit ++ tail) =
      some (x % 2^(i+n), tail) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, StateT.run_bind, List.map_cons,
      List.cons_append, readDigit_bits, Option.bind_eq_bind, Option.bind_some]
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

private theorem readWord_bits (x : BitVec n) (tail : Bits) :
    (readWord n).run (wordBits x ++ tail) = some (x.toNat, tail) := by
  unfold readWord wordBits
  simp only [List.range_eq_range', Std.Legacy.Range.forIn_eq_forIn_range', bind_pure,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  simpa only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.mod_eq_of_lt x.isLt] using!
    readDigits_bits x.toNat 0 n tail

private theorem readWrite_bits (w : Host.Write) (tail : Bits) :
    readWrite.run (writeBits w ++ tail) = some (w, tail) := by
  cases w <;> simp [readWrite, readByte, writeBits, StateT.run_bind, readBit_cons, readWord_bits]

private theorem readWrites_bits (ws : List Host.Write) (tail : Bits) :
    (List.ofFnM (n := ws.length) fun _ => readWrite).run (ws.flatMap writeBits ++ tail) =
      some (ws, tail) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, List.ofFnM_succ,
      StateT.run_bind, readWrite_bits, Option.bind_eq_bind, Option.bind_some, ih, StateT.run_pure]
    rfl

private theorem readByte_bits (b : UInt8) (tail : Bits) :
    readByte.run (wordBits b.toBitVec ++ tail) = some (b, tail) := by
  simp [readByte, readWord_bits]

private theorem readBytes_bits (bytes : List UInt8) :
    (Array.ofFnM (n := bytes.length) fun _ => readByte).run
        (bytes.flatMap fun b => wordBits b.toBitVec) =
      some (bytes.toArray, []) := by
  induction bytes with
  | nil => simp
  | cons b bytes ih =>
    simp only [List.length_cons, List.flatMap_cons, Array.ofFnM_succ', StateT.run_bind]
    simp [readByte_bits, ih]

private theorem parseReceipt_bits (r : Receipt) :
    Receipt.parse (bits r) = some (r, []) := by
  obtain ⟨⟨ws, status⟩, ⟨bytes⟩⟩ := r
  change Receipt.parse.run ((listBits writeBits ws ++ wordBits status.toBitVec) ++
      listBits (fun b : UInt8 => wordBits b.toBitVec) bytes.toList) = _
  simp only [Receipt.parse, listBits, List.append_assoc, StateT.run_bind, readLength_bits,
    Option.bind_eq_bind, Option.bind_some, readWrites_bits, readWord_bits, readBytes_bits]
  simp

@[simp] theorem readReceipt_bits (r : Receipt) : readReceipt (bits r) = some r := by
  simp [readReceipt, parseReceipt_bits]

theorem receipt_bits_injective : Function.Injective (bits (α := Receipt)) :=
  fun x y h => Option.some.inj (by rw [← readReceipt_bits x, ← readReceipt_bits y, h])

/-! ## Delimited encodings -/

private def Delimited (encode : α → Bits) : Prop :=
  ∀ {x y : α} {s t : Bits}, encode x ++ s = encode y ++ t → x = y ∧ s = t

private theorem length_delimited : Delimited (bits (α := Nat)) := by
  intro x y s t eq
  apply Prod.mk.inj
  apply Option.some.inj
  rw [← readLength_bits, eq, readLength_bits]

private theorem byte_delimited : Delimited (fun b : UInt8 => wordBits b.toBitVec) := by
  intro x y s t eq
  apply Prod.mk.inj
  apply Option.some.inj
  rw [← readByte_bits, eq, readByte_bits]

private theorem Delimited.list {encode : α → Bits} (h : Delimited encode) :
    Delimited (listBits encode) := by
  intro xs ys s t eq
  simp only [listBits, List.append_assoc] at eq
  obtain ⟨len, data⟩ := length_delimited eq
  clear eq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, data⟩
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.flatMap_cons, List.append_assoc] at data
      obtain ⟨rfl, rest⟩ := h data
      obtain ⟨rfl, rfl⟩ := ih (Nat.succ.inj len) rest
      exact ⟨rfl, rfl⟩

private theorem stdin_delimited : Delimited (bits (α := Stdin)) := byte_delimited.list

private theorem bytes_delimited : Delimited (bits (α := ByteArray)) := by
  intro x y s t eq
  obtain ⟨data, rest⟩ := stdin_delimited (x := x.data.toList) (y := y.data.toList) eq
  exact ⟨ByteArray.ext (Array.toList_inj.mp data), rest⟩

private theorem string_delimited : Delimited (fun s : String => bits s.toUTF8) := by
  intro x y s t eq
  obtain ⟨data, rest⟩ := bytes_delimited eq
  exact ⟨String.toByteArray_inj.mp data, rest⟩

private theorem publicInput_delimited : Delimited (bits (α := PublicInput)) := by
  rintro ⟨⟨rom, args⟩, log⟩ ⟨⟨rom', args'⟩, log'⟩ s t eq
  change ((bits rom ++ listBits (fun a : String => bits a.toUTF8) args) ++ bits log) ++ s =
    ((bits rom' ++ listBits (fun a : String => bits a.toUTF8) args') ++ bits log') ++ t at eq
  simp only [List.append_assoc] at eq
  obtain ⟨rfl, rest⟩ := bytes_delimited eq
  obtain ⟨rfl, bound⟩ := string_delimited.list rest
  obtain ⟨rfl, rfl⟩ := length_delimited bound
  exact ⟨rfl, rfl⟩

theorem claim_bits_injective : Function.Injective (bits (α := PublicInput × Receipt)) := by
  rintro ⟨x, r⟩ ⟨x', r'⟩ eq
  change bits x ++ bits r = bits x' ++ bits r' at eq
  obtain ⟨rfl, rest⟩ := publicInput_delimited eq
  exact congrArg (Prod.mk x) (receipt_bits_injective rest)

theorem choice_bits_injective : Function.Injective (bits (α := Run × ByteArray)) := by
  rintro ⟨⟨x, w, y, h⟩, b⟩ ⟨⟨x', w', y', h'⟩, b'⟩ eq
  change (bits x ++ (bits w ++ (bits x.steps ++ bits y))) ++ bits b =
      (bits x' ++ (bits w' ++ (bits x'.steps ++ bits y'))) ++ bits b' at eq
  simp only [List.append_assoc] at eq
  obtain ⟨rfl, rest⟩ := publicInput_delimited eq
  obtain ⟨rfl, afterStdin⟩ := stdin_delimited rest
  have same : Receipt.mk y b = Receipt.mk y' b' :=
    receipt_bits_injective (List.append_cancel_left afterStdin)
  cases same
  rfl

end Uxn.ZK
