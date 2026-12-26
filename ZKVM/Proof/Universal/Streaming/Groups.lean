import ZKVM.Proof.Universal.Journal

/-! Cache exact opened preimages in place of their delayed evaluations.
Removing old entries by bucket avoids triggering an evaluation just to
replace it. A collision may evict an unrelated cache entry, whose bits
remain available through the unchanged journal. -/
namespace Uxn.ZK.Proof.Universal.Streaming
open Journal RO

structure Answered (t : History) where
  address : Address
  value : Bits
  valid : Settled t address value

abbrev CacheMap := Std.HashMap Address Bits

private def install {t : History} (xs : List (Answered t)) (m : CacheMap) : CacheMap :=
  xs.foldl (fun acc x => acc.insert x.address x.value) m

private def Valid (t : History) (m : CacheMap) :=
  ∀ a v, m[a]? = some v → Settled t a v

private theorem valid {t : History} (xs : List (Answered t)) (m : CacheMap) (ok : Valid t m) :
    Valid t (install xs m) := by
  induction xs generalizing m with
  | nil => exact ok
  | cons x xs ih =>
    apply ih (m.insert x.address x.value)
    intro a v hit
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i same
      obtain rfl := eq_of_beq same
      obtain rfl := Option.some.inj hit
      exact x.valid
    · exact ok _ _ hit

def refresh (s : Journal.State) (xs : List (Answered s.oracle.table)) : Journal.State :=
  let keys := Std.HashSet.ofList (xs.map (fun a => a.address.2.fingerprint))
  let rest := s.groups.filter fun a _ => !keys.contains a.2.fingerprint
  {s with
    groups := install xs rest
    valid := valid xs rest (by
      intro a v hit
      rw [Std.HashMap.getElem?_filter] at hit
      exact s.valid a v (Option.pfilter_eq_some_iff.mp hit).choose)}

theorem refresh_eq (s : Journal.State) (xs : List (Answered s.oracle.table)) :
    (refresh s xs).oracle = s.oracle := rfl

end Uxn.ZK.Proof.Universal.Streaming
