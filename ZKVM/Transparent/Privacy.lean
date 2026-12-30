import ZKVM.Transparent.Realization

/-! Lift the two-tape STARK coupling through the actual wire format to
any bounded future consisting of ordinary reads. The observer receives
the encoded receipt and the same oracle used by the producer. -/
namespace Uxn.ZK.Transparent
open Proof.Oracles
open Proof.Universal
open Proof.Uniform (Distance Gap tally)
open Proof.Realization (Aligned)
open Code (bits)
open private Family.deliver from ZKVM.Proof.Universal.Privacy.Distance
open private bounded from ZKVM.Proof.Realization.Transfer

noncomputable section
variable {m n B u v e : Nat}

def watch (r : Run) (w : Observer) (calls : ∀ z, Calls m (w z))
    (ordinary : ∀ z, (w z).ReadOnly) : Proof.View.Watch m where
  see t := ((w (Proof.Privacy.message r.input r.output (t,⟨fun _ => false,[]⟩)).1).bind
      (fun z => .done (z == some true))).run reference
  bound _ := ((calls _).map (· == some true)).reads
    ((ordinary _).bind fun _ => .done _)

theorem verdict (r : Run) (w : Observer) (calls : ∀ z, Calls m (w z))
    (ordinary : ∀ z, (w z).ReadOnly) (out : Proof.Protocol.Transcript × Proof.Oracle) :
    observe w (Proof.Privacy.message r.input r.output out) =
      ((watch r w calls ordinary).verdict out).toNat := by
  simp only [observe,win,Proof.View.Watch.verdict,watch,Tree.run_bind]
  rfl

abbrev original := Proof.real (raw execution uxn.argument)
abbrev dummy := Proof.Universal.view uxn.argument

def statistic (F : Proof.Producer) (n : Nat) (r : Run) (v : Nat) (w : Observer)
    (g : Proof.Oracle) := tally v fun p => observe w (F n r p g)

theorem raw_gap {W : Type} {front : Front W} (f : Family front) (allowed : f.Space)
    (r : Run) (w : Observer) (calls : ∀ z, Calls m (w z))
    (ordinary : ∀ z, (w z).ReadOnly) (h : Proof.RO.History)
    (a : f.need n r ≤ u) (b : f.need n r ≤ v) :
    Distance (3*n) (2^v * Privacy.fee (f.task n r.input r.output).height h.length m) u h
      (statistic (Proof.real (raw front (f.argument f.simulation))) n r v w)
      (statistic (Proof.Universal.view (f.argument f.simulation)) n r v w) := by
  let i := f.task n r.input r.output
  let label := Proof.Protocol.statement (r.input,r.output)
  have room : Privacy.Room n i.capacity i.height i.base i.aux i.slots u v :=
    ⟨(Nat.le_add_right ..).trans a,(Nat.le_add_left ..).trans b⟩
  have ok : i.circuit.Honest (f.source n r) := f.realize n _ _ _ (front.honest r)
  have real_eq (p : Coins) (g : Proof.Oracle) :
      observe w (Proof.real (raw front (f.argument f.simulation)) n r p g) =
        (Privacy.witness i.circuit (f.source n r) label (watch r w calls ordinary) p g).toNat := by
    rw [Family.deliver f]
    unfold Privacy.witness
    rw [verdict r w calls ordinary]
  have dummy_eq (p : Coins) (g : Proof.Oracle) :
      observe w (Proof.Universal.view (f.argument f.simulation) n r p g) =
        (Privacy.sim i.circuit label (watch r w calls ordinary) p g).toNat :=
    by
      have eq := verdict r w calls ordinary (i.circuit.simulate label p g)
      simp only [Proof.Universal.view,Family.argument,Family.simulation,Option.map_some,
        Privacy.sim,Proof.Privacy.message,i,label] at eq ⊢
      exact eq
  simp only [Distance,statistic,real_eq,dummy_eq]
  exact Privacy.gap i.circuit (f.source n r) label
    (watch r w calls ordinary) room h (allowed n _ _) ok

private theorem uniform_draws {R : Party} {F : Proof.Producer}
    (ok : Aligned (interpret R) F) (n B : Nat) :
    ∃ k, ∀ v ≥ k, ∀ (r : Run) (s : ByteArray), (bits (r,s)).length ≤ B →
      ∀ w, sample R n r v w = statistic F n r v w := by
  choose key same using fun r => (ok n r).count
  obtain ⟨k,le⟩ := bounded B fun x =>
    match Code.decode (Run × ByteArray) (some x) with
    | some (r,_) => key r
    | none => 0
  refine ⟨k,fun v hv r s small w => ?_⟩
  have l := le _ small
  rw [Code.decode_bits ?_ (r,s)] at l
  · funext g
    exact same r v (Nat.le_trans l hv) (fun f => observe w (f g))
  · exact choice_bits_injective

def fee (leaves m : Nat) :=
  3*(2*leaves*(2*m+2*leaves) + leaves*(m+leaves)) + 3*leaves*m

theorem fee_bound {x l j : Nat} (le : 2^(x+4) ≤ l) (len : j ≤ m) :
    Privacy.fee x j m ≤ fee l m := by
  have nodes : Proof.RO.Merkle.nodeCount (x+4) ≤ 2*l := by
    have count := Proof.RO.Merkle.count_eq (x+4)
    rw [Nat.pow_succ] at count
    omega
  unfold Privacy.fee Privacy.freshFee fee
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul nodes (Nat.add_le_add (Nat.mul_le_mul_left _ len) nodes))
    (Nat.mul_le_mul le (Nat.add_le_add len le))))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))

theorem local_bound {R I : Party} (real : Aligned (interpret R) original)
    (ideal : Aligned (interpret I) dummy) (n B m q l : Nat)
    (leaves : ∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ B →
      2^(Limits.depth n r.input+4) ≤ l) :
    ∃ v k, q ≤ v ∧ Local R I n B v m k (fee l m) := by
  obtain ⟨a,ha⟩ := uniform_draws real n B
  obtain ⟨b,hb⟩ := uniform_draws ideal n B
  obtain ⟨k,le⟩ := bounded B fun x =>
    match Code.decode (Run × ByteArray) (some x) with
    | some (r,_) => uxn.family.need n r
    | none => 0
  let v := max q (max k (max a b))
  refine ⟨v,k,le_max_left ..,?_⟩
  intro r s small w calls ro h len u space
  rw [ha v (by unfold v; omega) r s small w,hb v (by unfold v; omega) r s small w]
  have size := le _ small
  rw [Code.decode_bits choice_bits_injective (r,s)] at size
  have needed : uxn.family.need n r ≤ k := size
  have allowed : uxn.family.Space := fun n x _ => Limits.masked n x
  have gap := raw_gap uxn.family allowed r w calls ro h (needed.trans space)
    (needed.trans (show k ≤ v by unfold v; omega))
  exact Gap.weaken gap (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (fee_bound (leaves r s small) len)))

end
end Uxn.ZK.Transparent
