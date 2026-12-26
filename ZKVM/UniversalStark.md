# The UXN STARK

[Whole.impl](Proof/Impl.lean) constructs the [specified system](ZK.lean)
for arbitrary ROMs. It pairs one prover and verifier with a proof of
`Secure`. The security parameter and the public step bound determine the
[trace and field dimensions](Proof/Universal/Limits.lean).

```sh
lake build ZKVM zk-scale
```

```lean
import ZKVM

open Uxn.ZK Uxn.ZK.Proof
#check (Whole.impl : Impl)
#check (Whole.impl.property : Secure Whole.impl.val)
#print axioms Whole.impl
#print axioms Whole.issue_complete
```

## From UXN to a receipt

1. [Interpreter.execute_iff](Interpreter/Execution.lean) relates the
   executable host to `Executes`, including the deadline and ROM size.
   [Valid.executes](Proof/Universal/Trace.lean) recovers a concrete stdin
   from a valid trace by taking the bytes consumed at input events. The
   program may leave a suffix unread. [Front.realizable](Proof/Universal/Architecture.lean)
   states the resulting equivalence between realizable public statements
   and valid traces.
2. [Processor.binding](Proof/Universal/Processor.lean) joins CPU transitions
   to memory, arguments and ordered writes. Several checks share one random
   challenge. [Outside.and](Proof/Universal/AdjacentAir/Peripherals/Binding.lean)
   adds their exceptional-set bounds. The set is fixed before choosing any
   reply to the challenge.
3. [Fri.Plan.emitWith](Proof/Universal/Fri/Prover.lean) performs every fold
   using a supplied commitment operation. [Refines.bind](Proof/Universal/Oracle.lean)
   and [emit_refines](Proof/Universal/Stream.lean) show why replacing the
   oracle representation preserves adaptive rounds, including the oracle
   seen by the next round.
4. [check_accepts](Proof/Universal/Architecture.lean) identifies the size
   bound, decoded transcript and final oracle of an accepting check.
   The same module combines the argument, the [shared-oracle simulation](Proof/Universal/Privacy/Private.lean)
   and the [clocked machines](Proof/Universal/GeneralMachine.lean) into the
   security proof.

## Run a ROM

```sh
ulimit -s 65520
.lake/build/bin/zk-scale N LOG_STEPS ROM NEW_PROOF_PATH [ARG ...] < private-input
```

The [driver](Main.lean) reads raw stdin. It times execution, then runs the
full prover, writes and rereads the proof bytes, and verifies the receipt
using the same ideal oracle. The proof file alone cannot reproduce that
oracle. Times are in nanoseconds. Proving includes the prover's own
execution. Entropy setup and the file round trip are timed separately.

For a smoke test, this ROM reads one private byte and writes its low bit.
The small parameter is for testing only.

```sh
dir=$(mktemp -d)
echo a001078010370080171680010920000e80121680011c8018178080800f1700 |
  xxd -r -p > "$dir/parity.rom"
head -c 1 /dev/urandom |
  .lake/build/bin/zk-scale 2 5 "$dir/parity.rom" "$dir/parity.proof"
```

The benchmark calls the same [issue](Proof/Universal/Scale/Issue.lean)
and [inspect](Proof/Universal/Scale/Verify.lean) functions as `Whole.impl`.
It supplies [packed random bytes](Proof/Universal/Scale/Entropy.lean) and
keeps the oracle paged between calls. The specification supplies coins by
machine position and observes the complete oracle table.

[Whole.issue_eq and Whole.inspect_eq](Proof/Impl.lean) prove equality of
the resulting receipt, updated oracle and verification decision with the
specified interfaces. `Whole.issue_iff` characterizes the output for the
given stdin. `Whole.issue_complete` proves that every honest run verifies
with the returned state. Soundness against a forger is a separate statement
in `Whole.impl.property.sound`.
