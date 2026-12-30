import ZKVM.Transparent.Reservation

/-! The executable uses random access to the expanded tape. Finite
preloading below is solely a uniqueness argument relating this pure
function to the input/output behavior of the clocked machine. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Universal
open Proof.Oracles (Protocol)
open Proof.Seed (Blocks)
open Proof.Executable (Request)

variable (H : Blocks) (n : Nat) (x : PublicInput) (w : Stdin) (r : Coins)

def system (oracle : Oracle) : System where
  prove n x w r := maskedReceipt (.single oracle) n x w
    (expand oracle n x.logSteps (r ∘ Request.position ⟨n,x,w⟩))
  verify := (maskedSystem oracle).verify

theorem complete (oracle : Oracle) : Complete (system oracle) := by
  intro n a c
  simpa only [system,maskedSystem,Scale.inflate_eq] using
    masked_complete oracle n a (Scale.inflate ⟨n,a.input,a.stdin⟩
      (expand oracle n a.input.logSteps (c ∘ Request.position ⟨n,a.input,a.stdin⟩)))

theorem forgery_eq (A : Forger) : forgery system A = forgery maskedSystem A := by
  simp only [forgery,system]
  rfl

theorem resolved (l : Length) :
    Proof.Seed.Resolves H.bit ((supply l).prove n x w r)
      (maskedReceipt H n x w (expand H.bit n x.logSteps r)) := by
  classical
  let d := width n x.logSteps
  let t := tag n (secret n r)
  let f := address n x r
  let words := (Finset.univ : Finset (Proof.Proximity.VectorBits d)).toList
  let ks := words.map (fun b => index t (List.ofFn b))
  have mem (i : Nat) : f i ∈ ks := List.mem_map.mpr
    ⟨Proof.Routing.bits d i,by simp [words],rfl⟩
  obtain ⟨keys,ok⟩ := resolves_masked H n x w (expand H.bit n x.logSteps r)
  refine ⟨ks ++ keys,fun g filled => ?_⟩
  have hit (i : Nat) : g.answer (f i) none = (H.bit (f i),g) := by
    simp only [Proof.Oracle.answer,filled _ (List.mem_append_left _ (mem i))]
  have stay (i : Nat) : advance f g i = g := by
    induction i with
    | zero => rfl
    | succ i ih => rw [advance,ih,hit]
  have read : draw f g = expand H.bit n x.logSteps r := by
    funext i
    rw [draw,stay,hit]
    rfl
  specialize ok g (fun k hk => filled _ (List.mem_append_right _ hk))
  simp only [supply]
  split
  · rename_i bad
    simpa only [raw,bad] using ok
  · rw [show address n x r = f from rfl,stay,read]
    exact ok

theorem implemented : ∃ P : Protocol, system = evaluate P := by
  obtain ⟨l,plan⟩ := ready
  obtain ⟨p,k,produce⟩ := Proof.Executable.Producer.machine (supply l) (accepts l) (rejects l) plan
  have plans := uxn_programs uxn_local uxn_stream
  obtain ⟨v,d,act⟩ := plans.checkBytes
  obtain ⟨j,accept⟩ := Proof.Executable.clocked (accept := check uxn.argument)
    (after := fun n x z g => (receive uxn.argument n x z g).2)
    act plans.succinct (fun n x z g h => Bool.eq_false_iff.mpr fun yes =>
      h ((check_accepts uxn.argument ..).mp yes).1)
  let P : Protocol := ⟨p,v.compile,max k j⟩
  have same : P.system.prove = Proof.Executable.Producer.prove (supply l) :=
    (produce (max k j) (le_max_left ..)).2 v.compile
  have verify : P.system.verify = check uxn.argument :=
    accept _ (le_max_right ..) p
  refine ⟨P,?_⟩
  funext oracle
  refine congrArg₂ System.mk ?_ ?_
  · funext n x w r
    have h := Proof.Seed.resolve_tree oracle _ (P.prove_read n x w r)
    have eq : (P.prove n x w r).run Proof.Oracles.reference = P.system.prove n x w r :=
      funext (P.prove_eq n x w r)
    rw [eq,same] at h
    exact (resolved (.single oracle) n x w _ l).unique h
  · funext n x z
    have h := (Proof.Seed.resolve_tree oracle _ (P.verify_read n x z)).matches
    have eq : (fun g => ((P.verify n x z).run Proof.Oracles.reference g).1) =
        P.system.verify n x z := funext (P.verify_eq n x z)
    rw [eq,verify] at h
    exact (Proof.Seed.matches_verify (.single oracle) n x z).unique h

theorem efficient : Efficient system := by
  obtain ⟨P,h⟩ := implemented
  rw [h]
  exact efficient_eval P

end Uxn.ZK.Transparent.Expanded
