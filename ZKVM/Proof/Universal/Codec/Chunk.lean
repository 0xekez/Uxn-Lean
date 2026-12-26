import ZKVM.Proof.Universal.Codec.Read

/-! A Rice-coded payload need not be examined when parsing its extent.
The deferred read retains the byte array and two integers. -/
namespace Uxn.ZK.Proof.Universal.Codec.Cursor
open Serial

@[noinline] private def delayed (w : Cursor) (n : Nat) (_ : Unit) : Bits := w.slice n

def chunk : Parse (Unit → Bits) := fun w => do
  let (q,u) ← w.unary
  let n := 256*q + Chunk.value (u.slice 8)
  if n+8 ≤ u.remaining then some (delayed (u.skip 8) n,u.skip (8+n)) else none

theorem chunk_reads : Reads Form.chunk (fun f => f ()) chunk := by
  constructor
  · intro w f v eq
    simp only [chunk,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at eq
    obtain ⟨q,u,a,b⟩ := eq
    let n := 256*q + Chunk.value (u.slice 8)
    change (if n+8 ≤ u.remaining then some (delayed (u.skip 8) n,u.skip (8+n))
      else none) = _ at b
    split at b
    · next le =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj b)
      have low : Chunk.low n = u.slice 8 := by
        have lt := Chunk.value_lt (u.slice 8)
        rw [Chunk.low,show n%256 = Chunk.value (u.slice 8)%256 by unfold n; omega]
        exact Chunk.low_value _ List.length_ofFn
      have div : n/256 = q := by
        have lt := Chunk.value_lt (u.slice 8)
        unfold n
        omega
      have first := split u 8 (by omega)
      have tail := split (u.skip 8) n (by rw [remaining_skip]; omega)
      rw [skip_skip] at tail
      rw [tail] at first
      rw [unary_reads.ok a,first]
      simp only [Form.chunk,delayed,slice,List.length_ofFn,div,low,id_eq,List.append_assoc]
    · contradiction
  · intro w x rest eq
    simp only [Form.chunk,List.append_assoc] at eq
    obtain ⟨q,u,a,rfl,b⟩ := unary_reads.read eq
    obtain ⟨_,s,t⟩ := consume u (Chunk.low x.length) _ b
    rw [Chunk.length_low] at s t
    have fit : x.length + 8 ≤ u.remaining := by
      rw [← length_view,b,List.length_append,Chunk.length_low,List.length_append]
      omega
    obtain ⟨_,payload,suffix⟩ := consume (u.skip 8) x _ t
    rw [skip_skip] at suffix
    exact ⟨delayed (u.skip 8) x.length,u.skip (8+x.length),
      by simp only [chunk,a,Option.bind_eq_bind,Option.bind,s,Chunk.value_low,
          Nat.div_add_mod,if_pos fit],payload,suffix⟩

end Uxn.ZK.Proof.Universal.Codec.Cursor
