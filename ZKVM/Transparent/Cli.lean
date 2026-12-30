import ZKVM.Transparent.Tiled
import ZKVM.Transparent.Ledger
import ZKVM.Programs

namespace Uxn.ZK.Transparent.Cli
open Proof.Universal

@[noinline] def run (f : α → β) (a : α) : IO β := return f a

def ticks : Nat → Host.State → Stdin → Nat → Nat
  | 0, _, _, i => i
  | n+1, s, w, i =>
    match s.next with
    | none => i+1
    | some (.step t) | some (.output _ t) => ticks n t w (i+1)
    | some (.input k) => ticks n (k w.head?) w.tail (i+1)
    | some (.readFile _ _ _ k) => ticks n (k none) w (i+1)

def dimensions (n : Nat) (exampleCase : Programs.Case) : IO Unit := do
  let x := exampleCase.x
  let start ← IO.monoNanosNow
  let some y ← run (Interpreter.execute x) exampleCase.w
    | throw (IO.userError "execution timed out")
  let elapsed := (← IO.monoNanosNow) - start
  unless y = exampleCase.expected do throw (IO.userError "wrong UXN output")
  let t := ticks x.steps (Host.initialState x.rom x.args) exampleCase.w 0
  let h := Limits.depth n x
  let w := (uxn.F n x y).width
  let k := uxn.width n x y
  let bits := Expanded.drawCount n x y
  let bytes := Fri.Budget.bytes n h w k 14 (h+1)
  IO.println s!"{exampleCase.name},{n},{x.steps},{t},{elapsed},{h},{w},{k},{3*n},{bits},{2^(h+4)*(k+14)*w/8},{bytes},{Ledger.calls n x y},{Ledger.calls n x y+bits}"

def profile (n : Nat) : IO Unit := do
  IO.println "case,n,deadline,ticks,exec_ns,height,field_bits,base_cols,seed_bits,expanded_bits,encoded_matrix_payload_bytes,proof_bound_bytes,transcript_bit_queries,total_bit_queries"
  for c in Programs.all do dimensions n c
  for i in [1,8,32,128,512,2048,8192,32768,65535] do
    dimensions n { Programs.summation i with name := s!"sum-{i}" }

private def readNat (s : String) : IO Nat :=
  match s.toNat? with
  | some x => pure x
  | none => throw (IO.userError s!"Expected a natural number, got {s}")

private def fresh (bits : Nat) : IO ByteArray := do
  let n := (bits+7)/8
  unless n.toUSize.toNat == n do throw (IO.userError "Tape exceeds address space")
  let v ← IO.getRandomBytes n.toUSize
  unless v.size == n do throw (IO.userError "Incomplete entropy read")
  return v

def proveFile (n : Nat) (x : PublicInput) (w : Stdin) (path : System.FilePath) : IO Unit := do
  if ← path.pathExists then throw (IO.userError "Receipt path already exists")
  let start ← IO.monoNanosNow
  let some y ← run (Interpreter.execute x) w | throw (IO.userError "UXN timeout or oversize ROM")
  let stop ← IO.monoNanosNow
  let draws := Expanded.drawCount n x y
  let calls := Ledger.calls n x y
  let privateBits := 3*n
  IO.eprintln s!"ticks={ticks x.steps (Host.initialState x.rom x.args) w 0} exec_ns={stop-start} private_bits={privateBits} expansion_queries={draws} transcript_queries={calls} protocol_bit_queries={calls+draws}"
  let before ← IO.monoNanosNow
  let r ← fresh privateBits
  let ready ← IO.monoNanosNow
  IO.eprintln s!"entropy_ns={ready-before} bytes={r.size} proving"
  let some z ← run (Tiles.issue n x w) r
    | throw (IO.userError "Proving failed")
  let proved ← IO.monoNanosNow
  unless z.output = y do throw (IO.userError "Incorrect output")
  let b := Wire.serialize z
  let parsed := Wire.parse b
  unless parsed.any (fun p => decide (p.output = y) && p.proofBytes == z.proofBytes) do
    throw (IO.userError "Serialization failed")
  IO.FS.writeBinFile path b
  IO.println s!"prove_ns={proved-ready} proof_bytes={z.proofBytes.size} receipt_bytes={b.size} wire_ns={(← IO.monoNanosNow)-proved}"

/-- Work implied by the current native 512-bit schedule on the accepted
bundle. This is separate from the logical read budget of the protocol.
The three original challenges are repeated when installing the final
path readers. Salts of the opened leaves are rederived. Without a
coefficient cache the unshifted bands consume one mask pass in total.
Each of the other two cosets needs a full pass per band. On the
large trees the stored pages regenerate 63 internal hashes. If the
tree holds only row roots, each opened row also regenerates all 16
leaves and 15 parents. The wide base layer has a larger cache.
The four label bits do not change the salt's offset modulo 512.
The FRI frontier regenerates the sibling subtrees below depth fourteen. -/
private def schedule (x : PublicInput) (y : PublicOutput) (b : Locate.Message) : IO Unit := do
  let h := Limits.depth 128 x
  let k := uxn.width 128 x y
  let c := uxn.cap 128 x y
  if (uxn.F 128 x y).width != 512 then return
  let copies := if Tiles.keep c h k then 1 else Ledger.passes h
  let words := (copies*k+14+(h+1)+2)*2^h
  let leaves := b.packets.filter (fun p => p.query.tree < 3)
  let reduced := fun tree : Nat =>
    if tree = 0 then decide (RowBatch.use 384 h) else decide (Vertical.use 384 h)
  let repeats := fun tree => if reduced tree then 17 else 1
  let openings := (leaves.map fun p => repeats p.query.tree).sum
  let reopenBlocks := (leaves.map fun p =>
    repeats p.query.tree * (((Circuit.rowIndex p.query.index * 384)%512 + 384 + 511)/512)).sum
  let again := b.commits.reverse.take 3
  let calls := Ledger.calls 128 x y
  let nodes := Ledger.nodes h
  let rebuilt := (b.packets.map fun p =>
    if Crown.usePages 384 p.query.height then
      if p.query.tree < 3 then (if reduced p.query.tree then 94 else 63)
      else Ledger.recompute (p.query.height-14)
    else 0).sum
  let challenges := ((b.commits ++ again).map fun a => (a.width 128+511)/512).sum
  let bits := calls + 384*rebuilt + Proof.Protocol.width 128 again + 512*words + (3*2^(h+4)+openings)*384
  let blocks := nodes + rebuilt + challenges + words + 3*2^(h+4)*3/2 + reopenBlocks
  IO.println s!"current_schedule_base_passes={copies} native_bit_reads={bits} native_blocks_512={blocks} reopened_salt_blocks={reopenBlocks} merkle_nodes={nodes} recomputed_nodes={rebuilt}"

def verifyFile (n : Nat) (x : PublicInput) (path : System.FilePath) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let start ← IO.monoNanosNow
  let ok ← run (Wire.verify n x) b
  let elapsed := (← IO.monoNanosNow)-start
  unless ok do throw (IO.userError s!"Rejected after {elapsed} ns")
  let some z := Wire.parse b | throw (IO.userError "Malformed output")
  let some bundle := Locate.decode (Proof.Protocol.statement (x,z.output)) z.proofBytes
    | throw (IO.userError "Malformed proof")
  let queries := Proof.Protocol.width n bundle.commits +
    (bundle.packets.map fun p => (p.query.height+1)*(3*n)).sum
  let leaves := (bundle.packets.filter (fun p => p.query.tree < 3)).length
  let heights := (bundle.packets.map fun p => p.query.height+1).sum
  let blocks := heights*((3*n+511)/512) +
    (bundle.commits.map fun c => (c.width n+511)/512).sum
  IO.println s!"accepted=true verify_ns={elapsed} proof_bytes={z.proofBytes.size} verifier_bit_queries={queries} verifier_blocks_512={blocks} salted_opens={leaves}"
  if n = 128 then schedule x z.output bundle

private def negative (n : Nat) (x : PublicInput) (path : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  unless Wire.verify n x bytes do throw (IO.userError "Invalid positive control")
  let some z := Wire.parse bytes | throw (IO.userError "Bad file")
  let p := z.proofBytes
  if lt : 0 < p.size then
    let changed := p.set 0 (p[0] ^^^ 1)
    have middle : p.size / 2 < p.size := by omega
    let body := p.set (p.size / 2) (p[p.size / 2] ^^^ 1)
    let y := {z.output with exitCode := z.output.exitCode ^^^ 1}
    for (label,statement,data) in [
        ("statement",{x with rom := x.rom.push 0},bytes),
        ("output",x,Wire.serialize {z with output := y}),
        ("proof prefix",x,Wire.serialize {z with proofBytes := changed}),
        ("proof body",x,Wire.serialize {z with proofBytes := body}),
        ("truncated",x,bytes.extract 0 (bytes.size-1)),
        ("extended",x,bytes.push 0)] do
      if Wire.verify n statement data then throw (IO.userError s!"Accepted modified {label}")
      IO.println s!"Rejected modified {label}"
  else throw (IO.userError "Empty proof")

private def selftest : IO Unit := do
  -- NIST SHAKE256_Msg0, first 512 output bits.
  let expected := ByteArray.mk #[70,185,221,43,11,168,141,19,35,59,63,235,116,62,235,36,
    63,205,82,234,98,184,27,130,181,12,39,100,110,213,118,47,215,93,196,221,216,192,
    242,0,203,5,1,157,103,181,146,246,252,130,28,73,71,154,180,134,64,41,46,172,179,
    183,196,190]
  unless Proof.Seed.Shake.hash ByteArray.empty 64 == expected do
    throw (IO.userError "SHAKE256 known-answer test failed")
  let d := Expanded.width 128 8
  let t := Expanded.tag 128 (Expanded.secret 128 (Scale.tape expected))
  let ctx := Expanded.page d t 0
  for start in [0,384,511,512,2^32-2,2^32,2^63+17] do
    unless Expanded.segment d t ctx start 13 == List.ofFn (fun i : Fin 13 =>
        publicHash.bit (Expanded.key d t (start+i.val))) do
      throw (IO.userError "Incorrect expansion block")
  for data in [ByteArray.empty,ByteArray.mk #[2,0,1,3,255]] do
    let z : Receipt := ⟨⟨[.stderr 2,.stdout 255,.stdout 1],65537⟩,data⟩
    let some r := Wire.parse (Wire.serialize z) | throw (IO.userError "Bad round trip")
    unless r.proofBytes == data && decide (r.output = z.output) do throw (IO.userError "Mismatch")
  let words : Vector (Geometry.Scalar 128 13) 6 := Vector.ofFn fun i =>
    BitVec.ofNat (Geometry.FieldAt 128 13).width (2^(i.val*100) + i.val)
  for n in [127,128,130] do
    let salt := List.replicate (3*n) true
    unless (Proof.Seed.Octets.fast n).row (c := 128) (h := 13) words salt ==
        (Compact.basic publicHash n).row (c := 128) (h := 13) words salt do
      throw (IO.userError "Packed row digest mismatch")
    for id in [1,2] do
      unless Proof.Seed.RowHash.digest n id (c := 128) (h := 13) words salt ==
          Compact.leaf publicHash (3*n) id
            (Proof.Columns.encodeRow (Geometry.FieldAt 128 13) words.get salt) do
        throw (IO.userError "Packed auxiliary or quotient digest mismatch")
  for frame in [[],[false,true],List.replicate 1121 true] do
    for len in [0,1,384,512,513] do
      unless publicHash.batch len frame == Proof.Seed.digest publicHash.bit len frame do
        throw (IO.userError "Block mismatch")
  for c in Programs.all do
    for data in [ByteArray.empty, ByteArray.mk #[0,0,0,0], ByteArray.mk #[1,2,3,4,5]] do
      if Wire.verify 128 c.x (Wire.serialize ⟨c.expected,data⟩) then
        throw (IO.userError "Accepted malformed transcript")
  IO.println "SHAKE256, seed expansion, receipt, block and malformed proof tests passed"

private def hashBench (bytes : Nat) : IO Unit := do
  let b ← fresh (8*bytes)
  let t ← IO.monoNanosNow
  let out ← run (fun buf => Proof.Seed.Shake.hash buf 64) b
  IO.println s!"bytes={bytes} shake_ns={(← IO.monoNanosNow)-t} first={out[0]?}"

private def input : IO Stdin := do
  let stream ← IO.getStdin
  let mut data := ByteArray.empty
  repeat
    let next ← stream.read 65536
    if next.isEmpty then break
    data := data ++ next
  return data.data.toList

def cli : List String → IO Unit
  | ["profile",n] => do profile (← readNat n)
  | ["selftest"] => selftest
  | ["hash",n] => do hashBench (← readNat n)
  | ["sum",size,path] => do
    let n ← readNat size
    unless 0 < n && n ≤ 65535 do throw (IO.userError "Sum fixture expects a positive UInt16")
    let c := Programs.summation n.toUInt16
    IO.FS.writeBinFile (path ++ ".rom") c.x.rom
    IO.FS.writeBinFile (path ++ ".in") ⟨c.w.toArray⟩
    IO.println s!"{c.x.logSteps}"
  | ["fixture",name,path] => do
    let some c := Programs.find? name | throw (IO.userError "Unknown case")
    IO.FS.writeBinFile (path ++ ".rom") c.x.rom
    IO.FS.writeBinFile (path ++ ".in") ⟨c.w.toArray⟩
    IO.println s!"{c.x.logSteps}"
  | cmd :: security :: steps :: rom :: path :: args => do
    let x : PublicInput := {rom := ← IO.FS.readBinFile rom, logSteps := ← readNat steps, args}
    let n ← readNat security
    match cmd with
    | "verify" => verifyFile n x path
    | "negative" => negative n x path
    | "prove" => proveFile n x (← input) path
    | _ => throw (IO.userError "Expected prove, verify or negative")
  | _ => throw (IO.userError "Use profile N, fixture NAME STEM, sum SIZE STEM, selftest, hash BYTES, or prove|verify|negative N LOG_STEPS ROM RECEIPT [GUEST_ARGS...]")

end Uxn.ZK.Transparent.Cli

def main := Uxn.ZK.Transparent.Cli.cli
