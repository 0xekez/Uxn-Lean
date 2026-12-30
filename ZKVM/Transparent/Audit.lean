import ZKVM

open Uxn.ZK.Transparent

#check (Uxn.ZK.impl : Uxn.ZK.Impl)
#print axioms Expanded.impl
#print axioms Expanded.efficient
#print axioms Expanded.complete
#print axioms Expanded.sound
#print axioms Expanded.zeroKnowledge

#print axioms Expanded.binding
#print axioms Expanded.sound128_d4
#print axioms Expanded.sound128_d5
#print axioms Expanded.sound128_d6
#print axioms Expanded.sound128_d7
#print axioms Expanded.sound128_d8
#print axioms Expanded.sound128_d9
#print axioms Expanded.advantage
#print axioms Expanded.privacy128

#print axioms Tiles.issue_eq
#print axioms Tiles.roundtrip
#print axioms Expanded.verify_serialized
#print axioms Expanded.accepted

-- Transcript queries, recomputation and the storage of each cache.
#print axioms Expanded.capacity
#print axioms Ledger.calls_eq
#print axioms Ledger.recompute_eq
#print axioms Ledger.passes_le
#print axioms Ledger.tradeoff
#print axioms RowBatch.passes
#print axioms RowBatch.projected
#print axioms Panels.concurrent
#print axioms Panels.Scores.bytes
#print axioms Series.mixCount
#print axioms Window.packed_size
#print axioms Spectrum.prepare_size
#print axioms Offsets.storage
