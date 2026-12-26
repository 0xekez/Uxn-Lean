import ZKVM.Proof.Universal.MemoryAir.Chain
import ZKVM.Proof.Universal.MemoryAir.Product

/-! The sorted table records one row per access. A valid table decodes to
a chain of updates with bounded timestamps. A byte is looked up in the
initial store only at the first visit to its address. -/
namespace Uxn.ZK.Proof.Universal.MemoryAir
open Cpu.Air Proximity
variable {R : Type} {h : Nat}

def checks [CommRing R] : Option (Packet R h) → List (Row R h) → List R
  | _, [] => []
  | prev, r :: rs => Row.residuals prev r ++ checks (some r.packet) rs

def Lookups (f : Binary) (m : Store) : Option (Packet f.K h) → List (Row f.K h) → Prop
  | _, [] => True
  | prev, r :: rs => Row.Lookup f m prev r ∧ Lookups f m (some r.packet) rs

def Aligned (f : Binary) : Option Entry → List (Row f.K h) → List Entry → Prop
  | _, [], [] => True
  | prev, r :: rs, q :: qs => Row.Represents f prev r q ∧ Aligned f (some q) rs qs
  | _, _, _ => False

theorem Aligned.packets {f : Binary} {prev : Option Entry}
    {rs : List (Row f.K h)} {ys : List Entry} (ha : Aligned f prev rs ys) :
    rs.map Row.packet = ys.map (Packet.honest f.K h) := by
  induction rs generalizing prev ys with
  | nil => cases ys <;> simp_all [Aligned]
  | cons r rs ih =>
    cases ys with
    | nil => exact False.elim ha
    | cons q qs =>
      rw [Aligned] at ha
      rw [List.map_cons,List.map_cons,ha.1.2.1,ih ha.2]

theorem Aligned.clocks {f : Binary} {prev : Option Entry}
    {rs : List (Row f.K h)} {ys : List Entry} (ok : Aligned f prev rs ys) :
    ∀ e ∈ ys, e.2 < 2^h := by
  induction rs generalizing prev ys with
  | nil => cases ys <;> simp_all [Aligned]
  | cons r rs ih =>
    cases ys with
    | nil => simp
    | cons q qs =>
      rw [Aligned] at ok
      exact List.forall_mem_cons.mpr ⟨ok.1.1,ih ok.2⟩

theorem correct (f : Binary) (m : Store) (prev : Option Entry) (rs : List (Row f.K h))
    (bound : ∀ p ∈ prev, p.2 < 2^h)
    (input : Lookups f m (prev.map (Packet.honest f.K h)) rs) :
    Vanish (checks (prev.map (Packet.honest f.K h)) rs) ↔
      ∃ ys, Aligned f prev rs ys ∧ Chain m prev ys := by
  induction rs generalizing prev with
  | nil => exact ⟨fun _ => ⟨[],trivial,trivial⟩,by simp [Vanish,checks]⟩
  | cons r rs ih =>
    rw [Lookups] at input
    rw [checks,vanish_append,Row.correct f m prev r bound input.1]
    have rest (q : Entry) (row : Row.Represents f prev r q) :
        Vanish (checks (some r.packet) rs) ↔
          ∃ ys, Aligned f (some q) rs ys ∧ Chain m (some q) ys := by
      have tail := input.2
      rw [row.2.1] at tail ⊢
      exact ih (some q) (by simpa using row.1) tail
    constructor
    · rintro ⟨⟨q,row,step⟩,tail⟩
      obtain ⟨ys,align,chain⟩ := (rest q row).mp tail
      exact ⟨q :: ys,⟨row,align⟩,step,chain⟩
    · rintro ⟨_|⟨q,qs⟩,align,chain⟩
      · exact False.elim align
      · rw [Aligned] at align
        rw [Chain] at chain
        exact ⟨⟨q,align.1,chain.1⟩,(rest q align.1).mpr ⟨qs,align.2,chain.2⟩⟩

def witness (f : Binary) (h : Nat) (m : Store) : Option Entry → List Entry → List (Row f.K h)
  | _, [] => []
  | prev, q :: qs => Row.honest f.K h m prev q :: witness f h m (some q) qs

theorem witness_ok (f : Binary) (m : Store) (prev : Option Entry) (ys : List Entry)
    (clocks : ∀ e ∈ ys, e.2 < 2^h) :
    Lookups f m (prev.map (Packet.honest f.K h)) (witness f h m prev ys) ∧
      Aligned f prev (witness f h m prev ys) ys := by
  induction ys generalizing prev with
  | nil => exact ⟨trivial,trivial⟩
  | cons q qs ih =>
    rw [List.forall_mem_cons] at clocks
    obtain ⟨look,tail⟩ := ih (some q) clocks.2
    rw [witness,Lookups,Aligned]
    refine ⟨⟨Row.honest_lookup f h m prev q,look⟩,⟨clocks.1,rfl,rfl,?_⟩,tail⟩
    cases prev <;> simp [Row.honest]

end Uxn.ZK.Proof.Universal.MemoryAir
