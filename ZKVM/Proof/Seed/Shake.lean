/-!
Byte-oriented SHAKE256 from NIST FIPS 202, sections 3–6 and appendix B.2.
https://doi.org/10.6028/NIST.FIPS.202

The rate is 1088 bits (136 bytes), leaving 512 bits of capacity. The
sponge keeps one partial rate block. Squeezing writes directly to the
result buffer and performs another permutation only on demand.
-/
namespace Uxn.ZK.Proof.Seed.Shake

/-- Lane axy stores A[x,y,z] at bit z. A flat record lets Lean keep
the 25 lanes as unboxed words. -/
private structure State where
  (a00 a10 a20 a30 a40 : UInt64)
  (a01 a11 a21 a31 a41 : UInt64)
  (a02 a12 a22 a32 a42 : UInt64)
  (a03 a13 a23 a33 a43 : UInt64)
  (a04 a14 a24 a34 a44 : UInt64)

@[inline] private def rot (a k : UInt64) : UInt64 :=
  (a <<< k) ||| (a >>> (64 - k))

@[inline] private def chi (a b c : UInt64) : UInt64 :=
  a ^^^ ((~~~ b) &&& c)

/-- FIPS 202 §3.2. The column corrections come from θ. The lane at
(x,y) after ρ and π comes from ((x+3y) mod 5,x) with its rotation from
Table 2 reduced modulo 64. Only lane (0,0) receives the ι constant. -/
private def round (s : State) (rc : UInt64) : State :=
  let c0 := s.a00 ^^^ s.a01 ^^^ s.a02 ^^^ s.a03 ^^^ s.a04
  let c1 := s.a10 ^^^ s.a11 ^^^ s.a12 ^^^ s.a13 ^^^ s.a14
  let c2 := s.a20 ^^^ s.a21 ^^^ s.a22 ^^^ s.a23 ^^^ s.a24
  let c3 := s.a30 ^^^ s.a31 ^^^ s.a32 ^^^ s.a33 ^^^ s.a34
  let c4 := s.a40 ^^^ s.a41 ^^^ s.a42 ^^^ s.a43 ^^^ s.a44
  let d0 := c4 ^^^ rot c1 1
  let d1 := c0 ^^^ rot c2 1
  let d2 := c1 ^^^ rot c3 1
  let d3 := c2 ^^^ rot c4 1
  let d4 := c3 ^^^ rot c0 1
  let b00 := s.a00 ^^^ d0
  let b10 := rot (s.a11 ^^^ d1) 44
  let b20 := rot (s.a22 ^^^ d2) 43
  let b30 := rot (s.a33 ^^^ d3) 21
  let b40 := rot (s.a44 ^^^ d4) 14
  let b01 := rot (s.a30 ^^^ d3) 28
  let b11 := rot (s.a41 ^^^ d4) 20
  let b21 := rot (s.a02 ^^^ d0) 3
  let b31 := rot (s.a13 ^^^ d1) 45
  let b41 := rot (s.a24 ^^^ d2) 61
  let b02 := rot (s.a10 ^^^ d1) 1
  let b12 := rot (s.a21 ^^^ d2) 6
  let b22 := rot (s.a32 ^^^ d3) 25
  let b32 := rot (s.a43 ^^^ d4) 8
  let b42 := rot (s.a04 ^^^ d0) 18
  let b03 := rot (s.a40 ^^^ d4) 27
  let b13 := rot (s.a01 ^^^ d0) 36
  let b23 := rot (s.a12 ^^^ d1) 10
  let b33 := rot (s.a23 ^^^ d2) 15
  let b43 := rot (s.a34 ^^^ d3) 56
  let b04 := rot (s.a20 ^^^ d2) 62
  let b14 := rot (s.a31 ^^^ d3) 55
  let b24 := rot (s.a42 ^^^ d4) 39
  let b34 := rot (s.a03 ^^^ d0) 41
  let b44 := rot (s.a14 ^^^ d1) 2
  ⟨chi b00 b10 b20 ^^^ rc, chi b10 b20 b30, chi b20 b30 b40, chi b30 b40 b00, chi b40 b00 b10,
   chi b01 b11 b21, chi b11 b21 b31, chi b21 b31 b41, chi b31 b41 b01, chi b41 b01 b11,
   chi b02 b12 b22, chi b12 b22 b32, chi b22 b32 b42, chi b32 b42 b02, chi b42 b02 b12,
   chi b03 b13 b23, chi b13 b23 b33, chi b23 b33 b43, chi b33 b43 b03, chi b43 b03 b13,
   chi b04 b14 b24, chi b14 b24 b34, chi b24 b34 b44, chi b34 b44 b04, chi b44 b04 b14⟩

/-- Round constants for Keccak-p[1600,24] from Algorithms 5 and 6. -/
private def constants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a,
  0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008a,
  0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089,
  0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800a, 0x800000008000000a, 0x8000000080008081,
  0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

private def permute (s : State) : State :=
  constants.foldl round s

/-- A full rate block is read directly. In the partial final block,
append the four SHAKE domain bits and the first padding bit. -/
private def word (block : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for j in [:8] do
    let i := off + j
    let b := if h : i < block.size then block[i] else if i = block.size then 0x1f else 0
    v := v ||| (b.toUInt64 <<< (8 * j.toUInt64))
  return v

/-- XOR the last padding bit into the top of lane (1,3). If the suffix
occupies the last byte, this combines with 0x1f to give 0x9f. -/
private def absorbBlock (s : State) (block : ByteArray) : State :=
  let last : UInt64 := if block.size < 136 then 0x8000000000000000 else 0
  permute ⟨
    s.a00 ^^^ word block 0, s.a10 ^^^ word block 8, s.a20 ^^^ word block 16, s.a30 ^^^ word block 24, s.a40 ^^^ word block 32,
    s.a01 ^^^ word block 40, s.a11 ^^^ word block 48, s.a21 ^^^ word block 56, s.a31 ^^^ word block 64, s.a41 ^^^ word block 72,
    s.a02 ^^^ word block 80, s.a12 ^^^ word block 88, s.a22 ^^^ word block 96, s.a32 ^^^ word block 104, s.a42 ^^^ word block 112,
    s.a03 ^^^ word block 120, s.a13 ^^^ word block 128 ^^^ last, s.a23, s.a33, s.a43,
    s.a04, s.a14, s.a24, s.a34, s.a44⟩

/-- Incremental state before the SHAKE suffix and padding. -/
structure Context where
  private mk ::
  private state : State
  private tail : ByteArray
  private short : tail.size < 136

def init : Context :=
  ⟨⟨0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0⟩,
    .emptyWithCapacity 136, by decide⟩

@[inline] def update (s : Context) (b : UInt8) : Context :=
  let block := s.tail.push b
  if h : block.size < 136 then ⟨s.state,block,h⟩
  else ⟨absorbBlock s.state block,.emptyWithCapacity 136,by decide⟩

def absorb (s : Context) (message : ByteArray) : Context :=
  message.foldl update s

private def lane (s : State) : Nat → UInt64
  | 0 => s.a00
  | 1 => s.a10
  | 2 => s.a20
  | 3 => s.a30
  | 4 => s.a40
  | 5 => s.a01
  | 6 => s.a11
  | 7 => s.a21
  | 8 => s.a31
  | 9 => s.a41
  | 10 => s.a02
  | 11 => s.a12
  | 12 => s.a22
  | 13 => s.a32
  | 14 => s.a42
  | 15 => s.a03
  | 16 => s.a13
  | _ => 0

@[inline] private def byte (s : State) (i : Nat) : UInt8 :=
  (lane s (i / 8) >>> (8 * (i % 8).toUInt64)).toUInt8

private def squeeze : Nat → State → Nat → ByteArray → ByteArray
  | 0, _, _, out => out
  | n+1, s, i, out =>
    if i = 136 then
      let t := permute s
      squeeze n t 1 (out.push (byte t 0))
    else
      squeeze n s (i+1) (out.push (byte s i))

/-- Finalize the absorbed message and return the first `length` bytes. -/
def finish (s : Context) (length : Nat) : ByteArray :=
  squeeze length (absorbBlock s.state s.tail) 0 (.emptyWithCapacity length)

/-- SHAKE256 on byte-aligned input and output. Length is in bytes. -/
def hash (message : ByteArray) (length : Nat) : ByteArray :=
  finish (absorb init message) length

end Uxn.ZK.Proof.Seed.Shake
