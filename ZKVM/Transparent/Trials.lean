import ZKVM.Transparent.Client

/-! The semantic clients read their coins at exactly the prover ticks.
No machine clock is charged to the distinguishing advantage in place
of an oracle query. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Oracles
open Proof.Universal
open Proof.Realization (Draws Aligned)
open Proof.Proximity (VectorBits)
open Proof.Executable (Request)
open Code (bits)
open private injective from ZKVM.Proof.Universal.Scale.Entropy
open private bounded from ZKVM.Proof.Realization.Transfer

noncomputable section
variable {F : Party} {n B v q : Nat}

def Depends (F : Party) :=
  ∀ n r (a b : Coins), (∀ i < length n r, a i = b i) → F n r a = F n r b

theorem ordinary : Ordinary (timed receipt) :=
  fun n r _ => (receipt_spec n r _).2.1

theorem nonwriting : Ordinary (timed compressed) :=
  fun n r _ => (fetch_read ..).bind fun _ => (receipt_spec n r _).2.1

theorem small : Depends compressed := by
  intro n r a b eq
  have same : secret n a = secret n b := congrArg List.ofFn
    (funext fun i => eq i.val (i.isLt.trans_le (seed_le n r)))
  rw [compressed,compressed,address,address,same]

theorem finite (df : Depends F) : FiniteParty (timed F) := by
  intro n r w
  let i : Proof.Executable.Request := ⟨n,r.input,r.stdin⟩
  let cost := fun a : VectorBits (length n r) => w (F n r (Proof.Uniform.tape a))
  refine ⟨Finset.univ.sup cost,fun c => ?_⟩
  let a : VectorBits (length n r) := fun j => c (i.position j.val)
  have eq : timed F n r c = F n r (Proof.Uniform.tape a) := by
    apply df
    intro j hj
    rw [Proof.Uniform.tape,dif_pos hj]
    rfl
  rw [eq]
  exact Finset.le_sup (f := cost) (Finset.mem_univ a)

theorem aligned (df : Depends F) : Aligned (interpret (timed F)) (interpret F) := by
  intro n r
  let i : Proof.Executable.Request := ⟨n,r.input,r.stdin⟩
  refine ⟨length n r,fun j => i.position j.val,?_,?_⟩
  · exact fun _ _ e => Fin.ext (injective i e)
  intro a b same
  unfold interpret timed
  rw [df n r _ b (fun j h => same ⟨j,h⟩)]

def horizon (n : Nat) (r : Run) :=
  let i : Proof.Executable.Request := ⟨n,r.input,r.stdin⟩
  Finset.univ.sup fun j : Fin (length n r) => i.position j.val + 1

private theorem enough (n B : Nat) :
    ∃ v, ∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ B → horizon n r ≤ v := by
  obtain ⟨k,h⟩ := bounded B fun x =>
    match Code.decode (Run × ByteArray) (some x) with
    | none => 0
    | some (r,_) => horizon n r
  refine ⟨k,fun r s le => ?_⟩
  have size := h _ le
  rw [Code.decode_bits choice_bits_injective (r,s)] at size
  exact size

def Limit (n B q : Nat) :=
  ∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ B →
    length n r + Queries.budget n r.input r.output ≤ q

private theorem laws (lim : Limit n B q)
    (time : ∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ B → horizon n r ≤ v) :
    Law (timed receipt) n B v q ∧ Law (timed compressed) n B v q := by
  have eq {F : Party} (df : Depends F) (r : Run) (s : ByteArray) (le : (bits (r,s)).length ≤ B)
      (a b : Coins) (prefixEq : ∀ j < v, a j = b j) :
      timed F n r a = timed F n r b := by
    apply df
    intro j hj
    exact prefixEq _ ((Finset.le_sup (f := fun k : Fin (length n r) =>
      Request.position ⟨n,r.input,r.stdin⟩ k.val + 1) (Finset.mem_univ (⟨j,hj⟩ : Fin (length n r)))).trans (time r s le))
  constructor
  · intro r s le
    exact ⟨fun _ => (receipt_spec n r _).1.weaken ((Nat.le_add_left ..).trans (lim r s le)),
      eq receipt_same r s le⟩
  · intro r s le
    exact ⟨fun _ => ((fetch_calls ..).bind fun _ => (receipt_spec n r _).1).weaken
      (lim r s le),eq small r s le⟩

theorem uniform (lim : Limit n B q) (lower : Nat) :
    ∃ v ≥ lower, Law (timed receipt) n B v q ∧ Law (timed compressed) n B v q := by
  obtain ⟨k,h⟩ := enough n B
  exact ⟨max lower k,le_max_left ..,laws lim fun r s le => (h r s le).trans (le_max_right ..)⟩

end
end Uxn.ZK.Transparent.Expanded
