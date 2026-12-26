import ZKVM.Proof.Universal.MemoryAir.Link

/-!
One sorted witness row holds 78 + 2h field elements including the eight
initial-value bits. The lookup premise below is necessary only on the
first visit to an address. The other transitions use the preceding byte.
-/
namespace Uxn.ZK.Proof.Universal.MemoryAir
open Cpu.Air Proximity Polynomial
variable {R : Type} {h : Nat}

structure Row (R : Type) (h : Nat) where
  packet : Packet R h
  range : Lane R 18
  init : Lane R 8
  link : Link R h

namespace Row

def Small [CommRing R] (d : Nat) (r : Row R[X] h) :=
  r.packet.Small d ∧ Bounded d r.range ∧ Bounded d r.init ∧ r.link.Small d

def honest (R : Type) [Zero R] [One R] (h : Nat) (m : Store)
    (prev : Option Entry) (e : Entry) : Row R h :=
  ⟨Packet.honest R h e,Packet.range R e,bits R (m e.1.addr),
    match prev with
    | none => ⟨fun _ => 0,fun _ => 0⟩
    | some p => Link.honest R h p e⟩

def transitionChecks [CommRing R] (prev : Option (Packet R h)) (r : Row R h) : List R :=
  match prev with
  | none => first r.init r.packet
  | some p => Link.residuals r.init p r.packet r.link

def residuals [CommRing R] (prev : Option (Packet R h)) (r : Row R h) : List R :=
  Packet.residuals r.packet r.range ++ transitionChecks prev r

def Lookup (f : Binary) (m : Store) (prev : Option (Packet f.K h)) (r : Row f.K h) : Prop :=
  ∀ a, r.packet.addr = bits f.K (addr a) →
    (∀ p ∈ prev, p.addr ≠ r.packet.addr) → r.init = bits f.K (m a)

def Represents (f : Binary) (prev : Option Entry) (r : Row f.K h) (q : Entry) : Prop :=
  q.2 < 2^h ∧ r.packet = Packet.honest f.K h q ∧ r.range = Packet.range f.K q ∧
    ∀ p ∈ prev, r.link = Link.honest f.K h p q

private theorem addr_injective (f : Binary) :
    Function.Injective (fun a => bits f.K (addr a)) := by
  intro a b same
  exact Loc.code_injective (by rw [← addr_val,← addr_val,bits_injective same])

theorem honest_lookup (f : Binary) (h : Nat) (m : Store) (prev : Option Entry) (e : Entry) :
    Lookup f m (prev.map (Packet.honest f.K h)) (honest f.K h m prev e) := by
  intro a eq _
  have same : e.1.addr = a := addr_injective f eq
  simp only [honest,same]

theorem correct (f : Binary) (m : Store) (prev : Option Entry) (r : Row f.K h)
    (bound : ∀ p ∈ prev, p.2 < 2^h)
    (lookup : Lookup f m (prev.map (Packet.honest f.K h)) r) :
    Vanish (residuals (prev.map (Packet.honest f.K h)) r) ↔
      ∃ q, Represents f prev r q ∧ Follows m prev q := by
  rw [residuals.eq_def,vanish_append,Packet.correct]
  have transition (q : Entry) (small : q.2 < 2^h) (eq : r.packet = Packet.honest f.K h q) :
      Vanish (transitionChecks (prev.map (Packet.honest f.K h)) r) ↔
      (∀ p ∈ prev, r.link = Link.honest f.K h p q) ∧ Follows m prev q := by
    have init := lookup q.1.addr (by rw [eq]; rfl)
    unfold transitionChecks
    cases prev with
    | none =>
      simp only [Option.map_none,eq,init (by simp),first_correct,Option.not_mem_none,
        false_implies,implies_true,true_and]
    | some p =>
      have reset : p.1.addr ≠ q.1.addr → r.init = bits f.K (m q.1.addr) := by
        intro ne
        apply init
        simp only [Option.map_some,Option.mem_some_iff,forall_eq',eq]
        exact fun same => ne (addr_injective f same)
      simp only [Option.map_some,Option.mem_some_iff,forall_eq',eq]
      exact Link.correct_on_reset f m p q r.link (bound p rfl) small _ reset
  constructor
  · rintro ⟨⟨q,small,eq,range⟩,step⟩
    obtain ⟨link,ok⟩ := (transition q small eq).mp step
    exact ⟨q,⟨small,eq,range,link⟩,ok⟩
  · rintro ⟨q,⟨small,eq,range,link⟩,ok⟩
    exact ⟨⟨q,small,eq,range⟩,(transition q small eq).mpr ⟨link,ok⟩⟩

end Row
end Uxn.ZK.Proof.Universal.MemoryAir
