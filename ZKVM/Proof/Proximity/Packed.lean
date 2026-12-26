import ZKVM.Proof.Proximity.Extension

/-! Packed arithmetic for the binary field tower. A word is little endian.
The quadratic step uses three variable products, one multiplication by
the distinguished element, and XOR. All widths use the same basis as
the extension tower, including for challenges and proof serialization. -/
namespace Uxn.ZK.Proof.Proximity.Binary.Packed

def bits (w : Nat) : VectorBits w ≃ BitVec w where
  toFun x := (BitVec.ofBoolListLE (List.ofFn x)).cast List.length_ofFn
  invFun x i := x.getLsbD i.val
  left_inv x := by
    funext i
    dsimp only
    rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
    simp [List.getD,i.isLt]
  right_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
    simp [List.getD,hi]

def decode (f : Binary) := (bits f.width).symm.trans f.encode

theorem xor (f : Binary) (x y : BitVec f.width) :
    decode f (x ^^^ y) = decode f x + decode f y := by
  refine Eq.trans ?_ (f.additive ((bits _).symm x) ((bits _).symm y))
  apply congrArg f.encode
  funext i
  exact BitVec.getLsbD_xor

def lo {w : Nat} (x : BitVec (w+w)) := x.setWidth w
def hi {w : Nat} (x : BitVec (w+w)) := (x >>> w).setWidth w

theorem split (f : Binary) (x : BitVec (f.width+f.width)) :
    decode f.double x = (⟨decode f (lo x), decode f (hi x)⟩ : f.Double) := by
  apply QuadraticAlgebra.ext
  · change f.encode (fun i => x.getLsbD i.val) = f.encode (fun i => (lo x).getLsbD i.val)
    congr 1
    funext i
    simp [lo,i.isLt]
  · change f.encode (fun i => x.getLsbD (f.width + i.val)) =
      f.encode (fun i => (hi x).getLsbD i.val)
    congr 1
    funext i
    simp [hi,i.isLt]

theorem join (f : Binary) (a b : BitVec f.width) :
    decode f.double (b ++ a) = (⟨decode f a,decode f b⟩ : f.Double) := by
  rw [split]
  have l : lo (b ++ a) = a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    simp [lo,BitVec.getLsbD_append,lt]
  have r : hi (b ++ a) = b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [hi,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_append]
    simp [lt]
  rw [l,r]

structure Ops (w : Nat) where
  mul : BitVec w → BitVec w → BitVec w
  scale : BitVec w → BitVec w
  inv : BitVec w → BitVec w

structure Correct (f : Binary) (a : Ops f.width) : Prop where
  mul : ∀ x y, decode f (a.mul x y) = decode f x * decode f y
  scale : ∀ x, decode f (a.scale x) = f.delta * decode f x
  inv : ∀ x, decode f (a.inv x) = (decode f x)⁻¹

def bit : Ops 1 := ⟨(· &&& ·),id,id⟩

def double {w : Nat} (a : Ops w) : Ops (w+w) where
  mul x y :=
    let p := a.mul (lo x) (lo y)
    let q := a.mul (hi x) (hi y)
    let r := a.mul (lo x ^^^ hi x) (lo y ^^^ hi y)
    (r ^^^ p) ++ (p ^^^ a.scale q)
  scale x := a.scale (lo x ^^^ hi x) ++ a.scale (a.scale (hi x))
  inv x :=
    let u := lo x ^^^ hi x
    let t := a.inv (a.mul (lo x) u ^^^ a.scale (a.mul (hi x) (hi x)))
    a.mul t (hi x) ++ a.mul t u

theorem bit_correct : Correct base bit := by
  have small (x : BitVec 1) : x = 0 ∨ x = 1 := by
    have h : x.toNat < 2 := x.isLt
    rw [← BitVec.toNat_inj,← BitVec.toNat_inj (y := (1 : BitVec 1))]
    change x.toNat = 0 ∨ x.toNat = 1
    omega
  constructor
  · intro x y
    rcases small x with rfl|rfl <;> rcases small y with rfl|rfl <;> decide
  · intro x
    rcases small x with rfl|rfl <;> decide
  · intro x
    change decode base x = (decode base x)⁻¹
    rcases small x with rfl|rfl
    · exact (inv_zero (G₀ := base.K)).symm
    · exact (inv_one (G := base.K)).symm

theorem neg (f : Binary) (x : f.K) : -x = x := neg_eq_of_add_eq_zero_right (f.cancel x)

theorem Correct.double {f : Binary} {a : Ops f.width} (ok : Correct f a) :
    Correct f.double (Packed.double a) := by
  constructor
  · intro x y
    dsimp only [Packed.double]
    change BitVec (f.width+f.width) at x y
    rw [join,split f x,split f y]
    change _ = (⟨decode f (lo x),decode f (hi x)⟩ : f.Double) * ⟨_,_⟩
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,xor,ok.mul,ok.scale,one_mul]
    · rw [← mul_assoc]
    · rw [add_mul,mul_add,mul_add]
      conv => lhs; rw [add_comm,← add_assoc,← add_assoc,← add_assoc,f.cancel,zero_add]
  · intro x
    dsimp only [Packed.double]
    rw [join,split f x]
    change _ = (⟨0,f.delta⟩ : f.Double) * _
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,xor,ok.scale,zero_mul,zero_add,
        one_mul,mul_add,mul_assoc]
  · intro x
    dsimp only [Packed.double]
    change BitVec (f.width+f.width) at x
    rw [join,split f x]
    change _ = (⟨decode f (lo x),decode f (hi x)⟩ : f.Double)⁻¹
    rw [QuadraticAlgebra.inv_def,QuadraticAlgebra.norm_def]
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star,smul_eq_mul,ok.mul,ok.inv,xor,ok.scale,sub_eq_add_neg,
        neg,one_mul,mul_add,mul_assoc]

def ops : (i : Nat) → Ops (tower i).width
  | 0 => bit
  | i+1 => double (ops i)

theorem correct (i : Nat) : Correct (tower i) (ops i) := by
  induction i with
  | zero => exact bit_correct
  | succ i ih => exact ih.double

/-- Natural powers are frequent in algebraic constraints. -/
def power {w : Nat} (a : Ops w) (one x : BitVec w) : Nat → BitVec w :=
  Nat.binaryRec (motive := fun _ => BitVec w) one fun b n t =>
    if n = 0 then (if b then x else one) else
      let sq := a.mul t t
      if b then a.mul sq x else sq

theorem power_correct {f : Binary} {a : Ops f.width} (ok : Correct f a)
    (x : BitVec f.width) (n : Nat) :
    decode f (power a ((decode f).symm 1) x n) = decode f x ^ n := by
  unfold power
  induction n using Nat.binaryRec with
  | zero => rw [Nat.binaryRec_zero,pow_zero,Equiv.apply_symm_apply]
  | bit b n ih =>
    rw [Nat.binaryRec_eq b n (.inl rfl)]
    by_cases zero : n = 0
    · subst n
      cases b <;> simp [Nat.bit_val]
    cases b <;> simp [zero,ok.mul,ih,Nat.bit_val,two_mul,pow_add]

@[instance_reducible] def field {f : Binary} {a : Ops f.width} (ok : Correct f a) : Field (BitVec f.width) := by
  let e := decode f
  letI : Zero (BitVec f.width) := ⟨e.symm 0⟩
  letI : One (BitVec f.width) := ⟨e.symm 1⟩
  letI : Add (BitVec f.width) := ⟨(· ^^^ ·)⟩
  letI : Mul (BitVec f.width) := ⟨a.mul⟩
  letI : Sub (BitVec f.width) := ⟨(· ^^^ ·)⟩
  letI : Neg (BitVec f.width) := ⟨id⟩
  letI : Inv (BitVec f.width) := ⟨a.inv⟩
  letI : Div (BitVec f.width) := ⟨fun x y => a.mul x (a.inv y)⟩
  letI : SMul ℕ (BitVec f.width) := ⟨fun n x => e.symm (n • e x)⟩
  letI : SMul ℤ (BitVec f.width) := ⟨fun n x => e.symm (n • e x)⟩
  letI : SMul ℚ≥0 (BitVec f.width) := ⟨fun n x => e.symm (n • e x)⟩
  letI : SMul ℚ (BitVec f.width) := ⟨fun n x => e.symm (n • e x)⟩
  letI : Pow (BitVec f.width) ℕ := ⟨power a (e.symm 1)⟩
  letI : Pow (BitVec f.width) ℤ := ⟨fun x n => e.symm (e x ^ n)⟩
  letI : NatCast (BitVec f.width) := ⟨fun n => e.symm n⟩
  letI : IntCast (BitVec f.width) := ⟨fun n => e.symm n⟩
  letI : NNRatCast (BitVec f.width) := ⟨fun n => e.symm n⟩
  letI : RatCast (BitVec f.width) := ⟨fun n => e.symm n⟩
  refine e.injective.field e (e.apply_symm_apply _) (e.apply_symm_apply _) (xor f) ok.mul
    (fun x => (neg f (e x)).symm) ?_ ok.inv ?_ ?_ ?_ ?_ ?_ (power_correct ok) ?_ ?_ ?_ ?_ ?_
  · intro x y
    rw [sub_eq_add_neg,neg]
    exact xor f x y
  · intro x y
    exact (ok.mul x (a.inv y)).trans (by rw [ok.inv,div_eq_mul_inv])
  all_goals intros; exact e.apply_symm_apply _

def binary {f : Binary} {a : Ops f.width} (ok : Correct f a) : Binary where
  K := BitVec f.width
  field := field ok
  eq := inferInstance
  width := f.width
  encode := bits _
  additive x y := by
    change bits f.width _ = bits f.width x ^^^ bits f.width y
    apply (decode f).injective
    rw [xor]
    simp only [decode,Equiv.trans_apply,Equiv.symm_apply_apply,f.additive]
  delta := (decode f).symm f.delta
  nonroot x := by
    intro h
    apply f.nonroot (decode f x)
    change power a ((decode f).symm 1) x 2 =
      (decode f).symm f.delta ^^^ a.mul ((decode f).symm 1) x at h
    have eq := congrArg (decode f) h
    rw [power_correct ok,xor,ok.mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq
    exact eq


/-- A single multiplication table at the byte boundary truncates the
recursion. Its entries are computed by the same recurrence and hence
do not require a trusted table of field constants. -/
def tabulate {w : Nat} (a : Ops w) : Ops w :=
  let products := Vector.ofFn fun i : Fin (2^w) =>
    Vector.ofFn fun j : Fin (2^w) => a.mul (.ofFin i) (.ofFin j)
  let scales := Vector.ofFn fun i : Fin (2^w) => a.scale (.ofFin i)
  let inverses := Vector.ofFn fun i : Fin (2^w) => a.inv (.ofFin i)
  ⟨fun x y => (products.get x.toFin).get y.toFin,
   fun x => scales.get x.toFin,
   fun x => inverses.get x.toFin⟩

theorem tabulate_eq {w : Nat} (a : Ops w) : tabulate a = a := by
  have mul : (tabulate a).mul = a.mul := by
    funext x y
    simp [tabulate,Vector.get]
    rfl
  have scale : (tabulate a).scale = a.scale := by
    funext x
    simp [tabulate,Vector.get]
    rfl
  have inv : (tabulate a).inv = a.inv := by
    funext x
    simp [tabulate,Vector.get]
    rfl
  change Ops.mk (tabulate a).mul (tabulate a).scale (tabulate a).inv = a
  rw [mul,scale,inv]

private def byte := tabulate (ops 3)

def cached : (i : Nat) → Ops (tower i).width
  | 0 => bit
  | i+1 => if h : i = 2 then h ▸ byte else double (cached i)

theorem ops_cached : ops = cached := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cached]
    by_cases h : i = 2
    · subst i
      exact (tabulate_eq (ops 3)).symm
    · erw [dif_neg h,ops,ih]

namespace Word
private def mult : Vector UInt8 65536 := Vector.ofFn fun i =>
  UInt8.ofBitVec ((cached 3).mul (BitVec.ofNat 8 (i.val / 256)) (BitVec.ofNat 8 (i.val % 256)))

private def scale : Vector UInt8 256 := Vector.ofFn fun i =>
  UInt8.ofBitVec ((cached 3).scale (BitVec.ofNat 8 i.val))

@[inline] def m8 (x y : UInt8) : UInt8 :=
  mult[x.toNat * 256 + y.toNat]'(by have := x.toNat_lt;have := y.toNat_lt;omega)
@[inline] def s8 (x : UInt8) : UInt8 := scale[x.toNat]'x.toNat_lt

theorem m8_eq (x y : UInt8) : (m8 x y).toBitVec = (ops 3).mul x.toBitVec y.toBitVec := by
  have := y.toNat_lt
  simp only [m8,mult,Vector.getElem_ofFn,ops_cached,
    show (x.toNat * 256 + y.toNat) / 256 = x.toNat by omega,
    show (x.toNat * 256 + y.toNat) % 256 = y.toNat by omega]
  simp
  rfl

theorem s8_eq (x : UInt8) : (s8 x).toBitVec = (ops 3).scale x.toBitVec := by
  simp [s8,scale,ops_cached]
  rfl

@[inline] def join16 (x y : UInt8) := (x.toUInt16 <<< 8) ||| y.toUInt16

theorem join16_eq (x y : UInt8) :
    (join16 x y).toBitVec = x.toBitVec ++ y.toBitVec := by
  have eq := BitVec.setWidth_append_eq_shiftLeft_setWidth_or (w'' := 16) (b := x.toBitVec) (b' := y.toBitVec)
  rw [BitVec.setWidth_eq] at eq
  exact eq.symm

def m16 (x y : UInt16) : UInt16 :=
  let a := x.toUInt8
  let b := (x >>> 8).toUInt8
  let c := y.toUInt8
  let d := (y >>> 8).toUInt8
  let p := m8 a c
  let q := m8 b d
  let r := m8 (a ^^^ b) (c ^^^ d)
  join16 (r ^^^ p) (p ^^^ s8 q)

def s16 (x : UInt16) : UInt16 :=
  let a := x.toUInt8
  let b := (x >>> 8).toUInt8
  join16 (s8 (a ^^^ b)) (s8 (s8 b))

theorem m16_eq (x y : UInt16) : (m16 x y).toBitVec = (ops 4).mul x.toBitVec y.toBitVec := by
  simp only [m16,join16_eq,UInt8.toBitVec_xor,m8_eq,s8_eq]
  rfl

theorem s16_eq (x : UInt16) : (s16 x).toBitVec = (ops 4).scale x.toBitVec := by
  simp only [s16,join16_eq,s8_eq,UInt8.toBitVec_xor]
  rfl

@[inline] def join32 (x y : UInt16) := (x.toUInt32 <<< 16) ||| y.toUInt32

theorem join32_eq (x y : UInt16) :
    (join32 x y).toBitVec = x.toBitVec ++ y.toBitVec := by
  have eq := BitVec.setWidth_append_eq_shiftLeft_setWidth_or (w'' := 32) (b := x.toBitVec) (b' := y.toBitVec)
  rw [BitVec.setWidth_eq] at eq
  exact eq.symm

def m32 (x y : UInt32) : UInt32 :=
  let a := x.toUInt16
  let b := (x >>> 16).toUInt16
  let c := y.toUInt16
  let d := (y >>> 16).toUInt16
  let p := m16 a c
  let q := m16 b d
  let r := m16 (a ^^^ b) (c ^^^ d)
  join32 (r ^^^ p) (p ^^^ s16 q)

def s32 (x : UInt32) : UInt32 :=
  let a := x.toUInt16
  let b := (x >>> 16).toUInt16
  join32 (s16 (a ^^^ b)) (s16 (s16 b))

theorem m32_eq (x y : UInt32) : (m32 x y).toBitVec = (ops 5).mul x.toBitVec y.toBitVec := by
  simp only [m32,join32_eq,UInt16.toBitVec_xor,m16_eq,s16_eq]
  rfl

theorem s32_eq (x : UInt32) : (s32 x).toBitVec = (ops 5).scale x.toBitVec := by
  simp only [s32,join32_eq,s16_eq,UInt16.toBitVec_xor]
  rfl

@[inline] def join64 (x y : UInt32) := (x.toUInt64 <<< 32) ||| y.toUInt64

theorem join64_eq (x y : UInt32) :
    (join64 x y).toBitVec = x.toBitVec ++ y.toBitVec := by
  have eq := BitVec.setWidth_append_eq_shiftLeft_setWidth_or (w'' := 64) (b := x.toBitVec) (b' := y.toBitVec)
  rw [BitVec.setWidth_eq] at eq
  exact eq.symm

def m64 (x y : UInt64) : UInt64 :=
  let a := x.toUInt32
  let b := (x >>> 32).toUInt32
  let c := y.toUInt32
  let d := (y >>> 32).toUInt32
  let p := m32 a c
  let q := m32 b d
  let r := m32 (a ^^^ b) (c ^^^ d)
  join64 (r ^^^ p) (p ^^^ s32 q)

def s64 (x : UInt64) : UInt64 :=
  let a := x.toUInt32
  let b := (x >>> 32).toUInt32
  join64 (s32 (a ^^^ b)) (s32 (s32 b))

theorem m64_eq (x y : UInt64) : (m64 x y).toBitVec = (ops 6).mul x.toBitVec y.toBitVec := by
  simp only [m64,join64_eq,UInt32.toBitVec_xor,m32_eq,s32_eq]
  rfl

theorem s64_eq (x : UInt64) : (s64 x).toBitVec = (ops 6).scale x.toBitVec := by
  simp only [s64,join64_eq,s32_eq,UInt32.toBitVec_xor]
  rfl
def op4 : Ops (tower 4).width where
  mul x y := (m16 (.ofBitVec x) (.ofBitVec y)).toBitVec
  scale x := (s16 (.ofBitVec x)).toBitVec
  inv := (cached 4).inv

theorem op4_eq : op4 = ops 4 := by
  have mul : op4.mul = (ops 4).mul := by
    funext a b
    exact m16_eq (.ofBitVec a) (.ofBitVec b)
  have scale : op4.scale = (ops 4).scale := by
    funext a
    exact s16_eq (.ofBitVec a)
  change Ops.mk op4.mul op4.scale (cached 4).inv = _
  rw [mul,scale,← ops_cached]

def op5 : Ops (tower 5).width where
  mul x y := (m32 (.ofBitVec x) (.ofBitVec y)).toBitVec
  scale x := (s32 (.ofBitVec x)).toBitVec
  inv := (cached 5).inv

theorem op5_eq : op5 = ops 5 := by
  have mul : op5.mul = (ops 5).mul := by
    funext a b
    exact m32_eq (.ofBitVec a) (.ofBitVec b)
  have scale : op5.scale = (ops 5).scale := by
    funext a
    exact s32_eq (.ofBitVec a)
  change Ops.mk op5.mul op5.scale (cached 5).inv = _
  rw [mul,scale,← ops_cached]

def op6 : Ops (tower 6).width where
  mul x y := (m64 (.ofBitVec x) (.ofBitVec y)).toBitVec
  scale x := (s64 (.ofBitVec x)).toBitVec
  inv := (cached 6).inv

theorem op6_eq : op6 = ops 6 := by
  have mul : op6.mul = (ops 6).mul := by
    funext a b
    exact m64_eq (.ofBitVec a) (.ofBitVec b)
  have scale : op6.scale = (ops 6).scale := by
    funext a
    exact s64_eq (.ofBitVec a)
  change Ops.mk op6.mul op6.scale (cached 6).inv = _
  rw [mul,scale,← ops_cached]

def words : (i : Nat) → Ops (tower i).width
  | 0 => bit
  | i+1 =>
    if h : i = 2 then h ▸ cached 3
    else if h : i = 3 then h ▸ op4
    else if h : i = 4 then h ▸ op5
    else if h : i = 5 then h ▸ op6
    else double (words i)

@[csimp] theorem exact_ops : ops = words := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [words]
    by_cases a : i = 2
    · subst i; exact congrFun ops_cached 3
    erw [dif_neg a]
    by_cases b : i = 3
    · subst i; exact op4_eq.symm
    erw [dif_neg b]
    by_cases c : i = 4
    · subst i; exact op5_eq.symm
    erw [dif_neg c]
    by_cases d : i = 5
    · subst i; exact op6_eq.symm
    erw [dif_neg d,ops,ih]

end Word
end Uxn.ZK.Proof.Proximity.Binary.Packed
