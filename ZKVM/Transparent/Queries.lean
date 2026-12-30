import ZKVM.Transparent.Privacy

/-! Count bit requests in the reference experiment by the actual tree sizes
and challenge widths. The layer passed to a continuation need not be honest.
Only the declared height and challenges determine the charge. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles (Tree reference)
open Proof.Protocol
open Proof.RO
open Proof.Universal.Circuit
open Proof.Universal
open Proof.Universal.Geometry

def Budgeted {α : Type} (ro : Bool) (q : Nat) (f : Read α) :=
  ∃ t : Client α, Calls q t ∧ (ro = true → t.ReadOnly) ∧ t.run reference = f

namespace Budgeted
variable {α β : Type} {q k : Nat} {ro : Bool} {f : Read α}

theorem of_reads (h : Reads q f) : Budgeted ro q f := by
  induction h with
  | result a n => exact ⟨.done a,.done ..,fun _ => .done _,rfl⟩
  | query key more ih =>
    choose t calls ordinary same using ih
    refine ⟨.ask key none t,.ask _ _ calls,fun h => .ask _ fun b => ordinary b h,?_⟩
    funext g
    rw [Tree.run,same]
    rfl

theorem bind {next : α → Read β} (h : Budgeted ro q f)
    (more : ∀ a, Budgeted ro k (next a)) : Budgeted ro (q+k) (f >>= next) := by
  obtain ⟨t,c,o,e⟩ := h
  choose u d p r using more
  refine ⟨t.bind u,c.bind d,fun h => (o h).bind fun a => p a h,?_⟩
  funext g
  rw [Tree.run_bind,e,r]
  rfl

theorem map (h : Budgeted ro q f) (w : α → β) :
    Budgeted ro q (fun g => (w (f g).1,(f g).2)) :=
  h.bind (k := 0) (next := fun a => pure (w a)) fun _ => of_reads (.result _ 0)

theorem write (s d : Bits) : Budgeted false d.length (Proof.Hiding.program s d) := by
  suffices h : ∀ xs : List (Bool × Nat), Budgeted false xs.length (fun g =>
      ((),xs.foldl (fun o p => (o.answer (Proof.RO.key s p.2) (some p.1)).2) g)) by
    have a := h d.zipIdx
    rw [List.length_zipIdx] at a
    exact a
  intro xs
  induction xs with
  | nil => exact of_reads (.result _ _)
  | cons p xs ih =>
    obtain ⟨t,c,_,e⟩ := ih
    refine ⟨.ask (Proof.RO.key s p.2) (some p.1) (fun _ => t),.ask _ _ (fun _ => c),
      by simp,?_⟩
    funext g
    rw [Tree.run,e]
    rfl
end Budgeted

namespace Queries
variable {ro : Bool} {n c h k l s : Nat}

def price (n d e : Nat) := Merkle.nodeCount d * (3*n) + (n + (2*n+e))

theorem layer (n : Nat) (ls : List Layer) (d : Draft) :
    Budgeted ro (price n d.height d.extra) (send n ls d) :=
  .of_reads ((Merkle.build_reads (3*n) d.id d.height d.rows).bind fun t =>
    (request_reads n ⟨d.data,t.root,d.extra⟩ (ls.map Layer.message)).bind fun _ => .result _ 0)

theorem programmed {q : Nat} (n : Nat) (ls : List Layer) (d : Draft) (r : Bits)
    (eq : q = price n d.height d.extra) (len : r.length = n + (2*n+d.extra)) :
    Budgeted false q (Privacy.program n ls d r) := by
  rw [eq]
  unfold price
  rw [← len]
  apply Budgeted.bind (Budgeted.of_reads (Merkle.build_reads ..))
  intro t
  exact (Budgeted.write _ _).bind (k := 0) fun _ => .of_reads (.result _ 0)

def rounds (n h : Nat) : Nat → Nat
  | 0 => price n 0 (FriSupport.extra n 0 h)
  | j+1 => price n (j+1+3) (FriSupport.foldExtra n 0 h) + rounds n h j

theorem emission {f : Proof.Proximity.Binary} {p : Nat} (a : Fri.Plan f n p h)
    (j : Nat) (le : j ≤ h) (ls : List Layer) (w : Fri.Point j → f.K) :
    Budgeted ro (rounds n h j) (a.emit j le ls w) := by
  induction j generalizing ls with
  | zero =>
    unfold Fri.Plan.emit
    rw [Fri.Plan.emitWith,rounds]
    exact (layer n ls (Fri.terminalWord f n h ls.length w)).bind (k := 0) fun _ => .of_reads (.result _ 0)
  | succ j ih =>
    unfold Fri.Plan.emit
    rw [Fri.Plan.emitWith,rounds]
    exact (layer n ls (Fri.draft f n h ls.length (j+1) w)).bind fun _ => ih ..

theorem fri {f : Proof.Proximity.Binary} {p : Nat} (a : Fri.Plan f n p h)
    (ls : List Layer) (w : Fri.Point h → f.K) :
    Budgeted ro (rounds n h h) (a.prove ls w) :=
  (emission a ..).bind (k := 0) fun _ => .of_reads (.result _ 0)

def count (n c h k l s : Nat) :=
  let base := price n (h+4) (scalarExtra n c h)
  base + (base + (price n (h+4) (mixExtra n c h (k+l) s) + rounds n (h+1) (h+1)))

private theorem commit {q k : Nat} (ls : List Layer) (d : Draft) (next : Layer → Read Transcript)
    (eq : k = price n d.height d.extra + q) (ok : ∀ a, Budgeted ro q (next a)) :
    Budgeted ro k (commitThen n ls d next) := by
  rw [eq]
  exact (layer n ls d).bind (next := next) ok

variable (v : Circuit n c h k l s) (label : Bits)

theorem actual (t : Witness c h k l) (r : Circuit.Randomness c h k l s) :
    Budgeted true (count n c h k l s) (v.prove label t r) := by
  unfold Circuit.prove Circuit.secondStage Circuit.lastStage Circuit.transmit
  unfold count
  apply commit _ _ _
  · rfl
  intro b
  apply commit _ _ _
  · rfl
  intro a
  apply commit _ _ _
  · rfl
  intro q
  exact fri ..

theorem simulated (p : Coins) :
    Budgeted false (count n c h k l s) (v.simulate label p) := by
  unfold Circuit.simulate Privacy.simulateWith Privacy.final
  unfold count
  apply commit _ _ _
  · rfl
  intro b
  apply commit _ _ _
  · rfl
  intro a
  refine Budgeted.bind (k := rounds n (h+1) (h+1)) ?_ (fun _ => fri ..)
  apply programmed
  · rfl
  simp only [Privacy.choose,List.length_ofFn]
  rfl

end Queries
end Uxn.ZK.Transparent
