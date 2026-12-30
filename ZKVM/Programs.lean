import ZKVM.ZK

/-!
Small UXN programs with independent expected outputs. All arithmetic, sorting,
sieving and text conversion take place in the guest. A 16-bit result is
written to stdout high byte first. Only `w` is private in each statement.
-/
namespace Uxn.ZK.Programs

structure Case where
  name : String
  description : String
  x : PublicInput
  w : Stdin
  expected : PublicOutput

private abbrev Bytes := List UInt8

private def exampleCase (name description : String) (logSteps : Nat)
    (rom expected : Bytes) (w : Stdin := []) : Case :=
  { name, description, x := { rom := ⟨rom.toArray⟩, logSteps }, w
    expected := ⟨expected.map Host.Write.stdout, 0⟩ }

private def be (x : UInt16) : Bytes := [(x >>> 8).toUInt8, x.toUInt8]

-- JCI adds its signed displacement to the address after the immediate.
private def loop (body : Bytes) : Bytes :=
  body ++ [0x20] ++ be (0 - (body.length + 3).toUInt16)

private def skipIf (body : Bytes) : Bytes :=
  [0x20] ++ be body.length.toUInt16 ++ body

private def put : Bytes := [0x80, 0x18, 0x17]  -- #18 DEO
private def putWord : Bytes := [0x04] ++ put ++ put  -- SWP

-- Install the callback at 0x0107. Skip EOF (type 4) and consume only
-- actual stdin events (type 1), including zero bytes.
private def stdinMap (body : Bytes) : Bytes :=
  [0xa0, 1, 7, 0x80, 0x10, 0x37, 0,          -- ;callback #10 DEO2 BRK
   0x80, 0x17, 0x16, 0x80, 1, 0x09] ++       -- #17 DEI #01 NEQ
  skipIf ([0x80, 0x12, 0x16] ++ body) ++ [0] -- #12 DEI ... BRK

private def firstByte (body : Bytes) : Bytes :=
  stdinMap (body ++ [0x80, 0x80, 0x80, 0x0f, 0x17]) -- #80 #0f DEO

private def fib : Case :=
  exampleCase "fib" "Fibonacci F(24)" 8 (
    [0xa0, 0, 0, 0xa0, 0, 1, 0xc0, 24] ++    -- #0000 #0001 #18r
    loop [0x24, 0x27, 0x38,                   -- SWP2 OVR2 ADD2   ( a b -- b a+b )
          0xc0, 1, 0x59, 0xcf] ++            -- #01r SUBr STHkr
    [0x42, 0x22] ++ putWord ++ [0])           -- POPr POP2
    (be 46368)

private def gcd : Case :=
  exampleCase "gcd" "Euclid's GCD of a private byte and 180" 8 (firstByte (
    [0x80, 0, 0x04, 0xa0, 0, 180] ++         -- #00 SWP #00b4
    loop [0x27, 0x27, 0x3b, 0x27, 0x3a,      -- OVR2 OVR2 DIV2 OVR2 MUL2
          0x25, 0x24, 0x39,                   -- ROT2 SWP2 SUB2  ( a b -- b a%b )
          0x26, 0x1d] ++                     -- DUP2 ORA
    [0x22] ++ putWord))                       -- POP2
    (be 36) [252]

private def sort : Case :=
  -- The shrinking upper bound lives on the return stack. LDZ2 and STZ2
  -- read and replace adjacent elements of the same zero-page array.
  let pairs : Bytes := [91, 5, 255, 0, 17, 42, 1, 83, 5, 64, 2, 8, 128, 13, 21, 3]
  let load := (List.range 8).flatMap fun i =>
    [0xa0] ++ (pairs.drop (2*i)).take 2 ++ [0x80, (2*i).toUInt8, 0x31]
  let compareSwap :=
    [0xb0, 0x8b] ++ skipIf [0x04] ++          -- LDZ2k LTHk ?{ SWP }
    [0x05, 0x8f, 0x31, 0x4f, 0x01,            -- ROT STHk STZ2 STHr INC
     0x06, 0xcf, 0x0b]                        -- DUP STHkr LTH
  exampleCase "sort" "Bubble sort of 16 bytes in place" 11 (
    load ++ [0xc0, 15] ++                     -- #0fr
    loop ([0x80, 0] ++ loop compareSwap ++    -- #00
          [0x02, 0xc0, 1, 0x59, 0xcf]) ++    -- POP #01r SUBr STHkr
    [0x42, 0x80, 0] ++                        -- POPr #00
    loop ([0x90] ++ put ++                    -- LDZk
          [0x01, 0x06, 0x80, 16, 0x0b]) ++   -- INC DUP #10 LTH
    [0]) [0, 1, 2, 3, 5, 5, 8, 13, 17, 21, 42, 64, 83, 91, 128, 255]

private def sieve : Case :=
  -- On overflow the new multiple is strictly below p. This lets one
  -- byte address the whole sieve, including the last cell at 0xff.
  let mark :=
    [0x06, 0x06, 0x18] ++                     -- DUP DUP ADD  ( p -- p 2p )
    loop [0x80, 1, 0x07, 0x11,                -- #01 OVR STZ
          0x07, 0x18, 0x8b] ++               -- OVR ADD LTHk ( p m -- p m+p flag )
    [0x02]                                    -- POP
  exampleCase "sieve" "Sieve of Eratosthenes below 256" 12 (
    [0x80, 2] ++                              -- #02
    loop ([0x90] ++ skipIf mark ++            -- LDZk
          [0x01, 0x06, 0x80, 16, 0x0b]) ++   -- INC DUP #10 LTH
    [0x02, 0xc0, 0, 0x80, 2] ++              -- POP #00r #02
    loop ([0x90] ++ skipIf [0x41] ++          -- LDZk ?{ INCr }
          [0x01, 0x06]) ++                    -- INC DUP
    [0x4f] ++ put ++ [0]) [54]                -- STHr

/-- One loop iteration per integer. The guest uses wrapping addition,
while the reference uses the closed form over natural numbers. -/
def summation (n : UInt16) : Case :=
  exampleCase "sum" s!"Sum from 1 to {n} modulo 65536" ((9*n.toNat + 14).log2 + 1) (
    [0xa0, 0, 0, 0xa0] ++ be n ++             -- #0000 #n
    [0x26, 0x1d, 0x80, 0, 0x08] ++           -- DUP2 ORA #00 EQU
    skipIf (loop [0x24, 0x27, 0x38, 0x24,     -- SWP2 OVR2 ADD2 SWP2
                  0xa0, 0, 1, 0x39,           -- #0001 SUB2
                  0x26, 0x1d]) ++             -- DUP2 ORA
    [0x22] ++ putWord ++ [0])                 -- POP2
    (be (n.toNat * (n.toNat + 1) / 2).toUInt16)

private def popcount : Case :=
  exampleCase "popcount" "Set bits in a private byte" 7 (firstByte (
    [0xc0, 0, 0x06, 0x80, 0, 0x08] ++        -- #00r DUP #00 EQU
    skipIf (loop [0x41, 0x06, 0x80, 1,        -- INCr DUP #01
                  0x19, 0x1c, 0x06]) ++       -- SUB AND DUP ( x -- x & (x-1) )
    [0x02, 0x4f] ++ put))                     -- POP STHr
    [6] [0xb7]

private def uppercase : Case :=
  exampleCase "uppercase" "Uppercase a private ASCII stream" 9 (stdinMap (
    [0x06, 0x80, 97, 0x0b,                    -- DUP #61 LTH
     0x07, 0x80, 122, 0x0a, 0x1d] ++          -- OVR #7a GTH ORA
    skipIf [0x80, 32, 0x19] ++ put))          -- #20 SUB
    "HELLO, UXN 123!".toUTF8.data.toList "Hello, Uxn 123!".toUTF8.data.toList

def all : List Case := [fib, gcd, sort, sieve, summation 1000, popcount, uppercase]

def find? (name : String) : Option Case := all.find? (·.name == name)

end Uxn.ZK.Programs
