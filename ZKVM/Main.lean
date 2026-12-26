import ZKVM.Proof.Impl

/-! End-to-end UXN benchmark. The private input is read from stdin.
Only the proof bytes are written out. The ideal oracle lives for the
duration of the session and must be shared by prover and verifier. -/
namespace Uxn.ZK.Proof.Universal.Scale

@[noinline] private def call (f : α → β) (x : α) : IO β := return f x

private def fresh (bits : Nat) : IO ByteArray := do
  let bytes := (bits+7)/8
  let a ← IO.getRandomBytes bytes.toUSize
  unless a.size == bytes do throw (IO.userError "incomplete entropy read")
  return a

/-- Reserve the tree digests and a margin for all Fiat–Shamir replies.
The run checks the actual number of fresh oracle bits before verifying. -/
private def capacity (n : Nat) (x : PublicInput) (y : PublicOutput) :=
  let h := Limits.depth n x
  let w := (uxn.F n x y).width
  10 * 2^(h+4) * (3*n) + (uxn.width n x y + 16 + 2*(h+1)) * w +
    (h+2) * (4*n*(h+4) + 3*n + h+4)

private def bench (n : Nat) (x : PublicInput) (w : Stdin) (path : String) : IO Unit := do
  let start ← IO.monoNanosNow
  let some y ← call (Interpreter.execute x) w
    | throw (IO.userError "UXN did not finish within the deadline")
  let executed ← IO.monoNanosNow
  let draws := drawCount n x y
  let reserve := capacity n x y
  IO.eprintln s!"n={n} logSteps={x.logSteps} depth={Limits.depth n x} field={(uxn.F n x y).width} coin_bits={draws} oracle_capacity={reserve}"
  let coins ← fresh draws
  let oracle ← fresh reserve
  IO.eprintln "Proving"
  let ready ← IO.monoNanosNow
  let (some z,g) ← call (issue n x w (.packed coins)) {tape := tape oracle}
    | throw (IO.userError "prover failed")
  let proved ← IO.monoNanosNow
  let used := g.used
  unless used ≤ 8 * oracle.size do throw (IO.userError "oracle entropy exhausted")
  unless z.output == y do throw (IO.userError "inconsistent UXN output")
  IO.eprintln s!"Proof bytes={z.proofBytes.size} fresh oracle bits={used} proving_ns={proved-ready}"
  IO.FS.writeBinFile path z.proofBytes
  let data ← IO.FS.readBinFile path
  unless data == z.proofBytes do throw (IO.userError "proof file mismatch")
  let receipt : Receipt := ⟨z.output,data⟩
  IO.eprintln "Verifying from disk with the shared oracle"
  let read ← IO.monoNanosNow
  let accepted ← call (inspect n x receipt) g
  let checked ← IO.monoNanosNow
  unless accepted do throw (IO.userError "receipt rejected")
  IO.println s!"output {repr receipt.output}"
  IO.println "n,log_steps,accepted,proof_bytes,coin_bits,fresh_oracle_bits,execute_ns,entropy_setup_ns,prove_ns,file_roundtrip_ns,verify_ns"
  IO.println (s!"{n},{x.logSteps},{accepted},{data.size},{draws},{used},{executed-start}," ++
    s!"{ready-executed},{proved-ready},{read-proved},{checked-read}")

def command (args : List String) : IO Unit := do
  let usage := "use zk-scale N LOG_STEPS ROM PROOF_PATH [ARG ...]"
  let ns :: ls :: rom :: proof :: argv := args | throw (IO.userError usage)
  let some n := ns.toNat? | throw (IO.userError usage)
  let some logSteps := ls.toNat? | throw (IO.userError usage)
  unless 0 < n do throw (IO.userError "positive security parameter required")
  if ← System.FilePath.pathExists proof then throw (IO.userError "proof path exists")
  let x : PublicInput := {rom := ← IO.FS.readBinFile rom, args := argv, logSteps}
  unless x.rom.size ≤ 0xff00 do throw (IO.userError "ROM exceeds 65280 bytes")
  bench n x (← (← IO.getStdin).readBinToEnd).toList proof

end Uxn.ZK.Proof.Universal.Scale

def main := Uxn.ZK.Proof.Universal.Scale.command
