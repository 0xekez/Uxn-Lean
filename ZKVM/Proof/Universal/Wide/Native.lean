import ZKVM.Proof.Universal.Wide.Convert

/-! Dispatch on the values of the operands. A twiddle with at most
16 or 32 significant bits multiplies each coordinate independently.
The general path handles arbitrary field elements, including cases in
which the transform points live outside those smaller subfields. -/
namespace Uxn.ZK.Proof.Universal.Wide
open Proximity Proximity.Binary Proximity.Binary.Packed Proximity.Binary.Packed.Word
open private narrow low64 low32 low64_eq from ZKVM.Proof.Proximity.WordMul

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

@[inline] private def by16 (x : UInt16) (y : UInt64) : UInt64 :=
  let a := y.toUInt32
  let b := (y >>> 32).toUInt32
  join64 (join32 (prod16 x (b >>> 16).toUInt16) (prod16 x b.toUInt16))
    (join32 (prod16 x (a >>> 16).toUInt16) (prod16 x a.toUInt16))

private theorem by16_eq (x : UInt16) (y : UInt64) :
    by16 x y = m64 (join64 0 (join32 0 x)) y := by
  rw [← low64_eq]
  simp only [by16,prod16_eq,low64,low32]

@[inline] private def by32 (x : UInt32) (y : UInt64) : UInt64 :=
  join64 (prod32 x (y >>> 32).toUInt32) (prod32 x y.toUInt32)

private theorem by32_eq (x : UInt32) (y : UInt64) :
    by32 x y = m64 (join64 0 x) y := by
  apply UInt64.toBitVec_inj.mp
  simp only [by32,prod32_eq,m32_eq,join64_eq,m64_eq]
  exact (narrow (correct 5) x.toBitVec y.toBitVec).symm

private theorem scalar_join {f : Binary} {a : Ops f.width} (ok : Correct f a)
    (x u v : BitVec f.width) :
    a.mul x v ++ a.mul x u = (Packed.double a).mul ((0 : BitVec f.width) ++ x) (v ++ u) := by
  rw [narrow ok]
  have l : lo (v ++ u) = u := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    simp [lo,BitVec.getLsbD_append,lt]
  have h : hi (v ++ u) = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [hi,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append]
    simp [lt]
  rw [l,h]

private theorem scalar8 (x u v : BitVec 256) :
    (ops 8).mul x v ++ (ops 8).mul x u =
      (ops 9).mul ((0 : BitVec 256) ++ x) (v ++ u) :=
  scalar_join (correct 8) x u v

namespace W512

@[inline] private def applyEach (f : UInt64 → UInt64) (y : W512) : W512 :=
  ⟨f y.x0, f y.x1, f y.x2, f y.x3, f y.x4, f y.x5, f y.x6, f y.x7⟩

def embed (x : UInt64) : W512 := ⟨x,0,0,0,0,0,0,0⟩

private theorem each_eq (f : UInt64 → UInt64) (x : UInt64)
    (e : ∀ y, f y = m64 x y) (y : W512) :
    (applyEach f y).bits = (ops 9).mul (embed x).bits y.bits := by
  have a (u v : UInt64) :
      (f v).toBitVec ++ (f u).toBitVec =
        (ops 7).mul ((0 : BitVec 64) ++ x.toBitVec) (v.toBitVec ++ u.toBitVec) := by
    rw [e,e,m64_eq,m64_eq]
    exact scalar_join (correct 6) _ _ _
  have b (u v r s : UInt64) :
      ((f s).toBitVec ++ (f r).toBitVec) ++ ((f v).toBitVec ++ (f u).toBitVec) =
        (ops 8).mul ((0 : BitVec 128) ++ ((0 : BitVec 64) ++ x.toBitVec))
          ((s.toBitVec ++ r.toBitVec) ++ (v.toBitVec ++ u.toBitVec)) := by
    rw [a,a]
    exact scalar_join (correct 7) _ _ _
  change (((f y.x7).toBitVec ++ (f y.x6).toBitVec) ++ ((f y.x5).toBitVec ++ (f y.x4).toBitVec)) ++
    (((f y.x3).toBitVec ++ (f y.x2).toBitVec) ++ ((f y.x1).toBitVec ++ (f y.x0).toBitVec)) = (ops 9).mul (embed x).bits y.bits
  rw [b,b]
  have e0 : (embed x).bits =
      (0 : BitVec 256) ++ ((0 : BitVec 128) ++ ((0 : BitVec 64) ++ x.toBitVec)) := by
    simp [embed,bits,high,low,W256.bits,W256.high,W256.low,W128.bits,W128.high,W128.low]
  have e1 : y.bits =
      ((y.x7.toBitVec ++ y.x6.toBitVec) ++ (y.x5.toBitVec ++ y.x4.toBitVec)) ++
      ((y.x3.toBitVec ++ y.x2.toBitVec) ++ (y.x1.toBitVec ++ y.x0.toBitVec)) := rfl
  rw [e0,e1]
  exact scalar8 ((0 : BitVec 128) ++ ((0 : BitVec 64) ++ x.toBitVec))
    ((y.x3.toBitVec ++ y.x2.toBitVec) ++ (y.x1.toBitVec ++ y.x0.toBitVec))
    ((y.x7.toBitVec ++ y.x6.toBitVec) ++ (y.x5.toBitVec ++ y.x4.toBitVec))

def short (x : UInt64) (y : W512) : W512 :=
  if x = join64 0 (join32 0 x.toUInt16) then applyEach (by16 x.toUInt16) y
  else if x = join64 0 x.toUInt32 then applyEach (by32 x.toUInt32) y
  else applyEach (prod64 x) y

theorem short_eq (x : UInt64) (y : W512) :
    (short x y).bits = (ops 9).mul (embed x).bits y.bits := by
  unfold short
  split
  · rename_i h
    apply each_eq
    intro z
    rw [by16_eq,← h]
  split
  · rename_i h
    apply each_eq
    intro z
    rw [by32_eq,← h]
  exact each_eq _ _ (prod64_eq x) y

@[inline] private def small (x : W512) : Bool :=
  x.x1 == 0 && x.x2 == 0 && x.x3 == 0 && x.x4 == 0 &&
    x.x5 == 0 && x.x6 == 0 && x.x7 == 0

private theorem small_eq (x : W512) (h : small x) : embed x.x0 = x := by
  cases x
  simp [small] at h
  rcases h with ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

def mul (x y : W512) : W512 :=
  if small x then short x.x0 y
  else if small y then short y.x0 x
  else full x y

theorem mul_eq (x y : W512) : (x.mul y).bits = (ops 9).mul x.bits y.bits := by
  unfold mul
  split
  · rename_i h
    rw [short_eq,small_eq x h]
  split
  · rename_i h
    rw [short_eq,small_eq y h]
    apply (decode (tower 9)).injective
    exact ((correct 9).mul y.bits x.bits).trans
      ((mul_comm _ _).trans ((correct 9).mul x.bits y.bits).symm)
  exact full_eq x y

end W512

def operations : Ops (tower 9).width where
  mul x y := ((W512.ofBits x).mul (W512.ofBits y)).bits
  scale x := (W512.ofBits x).scale.bits
  inv x := (W512.ofBits x).inv.bits

theorem operations_eq : operations = ops 9 := by
  have mul : operations.mul = (ops 9).mul := by
    funext x y
    exact (W512.mul_eq (.ofBits x) (.ofBits y)).trans
      (congrArg₂ (ops 9).mul (W512.bits_ofBits x) (W512.bits_ofBits y))
  have inv : operations.inv = (ops 9).inv := by
    funext x
    exact (W512.inv_eq (.ofBits x)).trans (congrArg (ops 9).inv (W512.bits_ofBits x))
  have scale : operations.scale = (ops 9).scale := by
    funext x
    exact (W512.scale_eq (.ofBits x)).trans (congrArg (ops 9).scale (W512.bits_ofBits x))
  change Ops.mk operations.mul operations.scale operations.inv = _
  rw [mul,scale,inv]

private theorem nativeCorrect : Correct (tower 9) operations := by
  rw [operations_eq]
  exact correct 9

def native (i : Nat) : Binary :=
  if i = 9 then binary nativeCorrect else Packed.Word.native i

theorem native_eq (i : Nat) : native i = binary (correct i) := by
  unfold native
  split
  · subst i
    exact congrArg (fun a : {a // Correct (tower 9) a} => binary a.property)
      (Subtype.ext operations_eq : (⟨operations,nativeCorrect⟩ : {a // Correct (tower 9) a}) =
        ⟨ops 9,correct 9⟩)
  · exact Packed.Word.native_eq i

end Uxn.ZK.Proof.Universal.Wide
