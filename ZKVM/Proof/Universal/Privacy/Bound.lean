import ZKVM.Proof.Universal.Privacy.Agreement
import ZKVM.Proof.Uniform.Total

/-!
An explicit advantage bound for every legal witness, observer and
prior history. Neither the simulator nor its programmed reply uses
the witness. The only loss is tree freshness and a hidden-salt guess.
-/
namespace Uxn.ZK.Proof.Universal.Privacy
open Geometry Proximity Protocol
open Uniform (Tapes Rare Gap tape tally oracle)
open Uxn.ZK.Proof.View (Watch)

def fee (h len m : Nat) := 3*freshFee h len + 3*2^(h+4)*m

variable {n c h k l s a b m : Nat} (v : Circuit n c h k l s)
    (w : Circuit.Witness c h k l) (label : Bits) (watch : Watch m)
    (room : Room n c h k l s a b) (t : RO.History)

def witness (r : Coins) (g : Oracle) :=
  watch.verdict (v.prove label w (Circuit.random n c h k l s r) g)

def sim (r : Coins) (g : Oracle) :=
  watch.verdict (v.simulate label r g)

include room in
theorem disagreement (space : 4*n*(s+1) ≤ 2^h) (ok : v.Honest w) :
    ∃ e : Equiv.Perm (Tapes a b), Rare (3*n) (fee h t.length m) (fun x =>
      witness v w label watch (tape x.2) (oracle t x) ≠
      sim v label watch (tape (e x).2) (oracle t (e x))) := by
  obtain ⟨e,eq⟩ := couple room t label v w space ok
  have small := observer room.full watch (visible (a := a) (b := b) v w label t)
    (closed v w label t) (fun x i out => stable v w label t room.full x i out _)
  refine ⟨e,((ready room t label).union small).cover ?_⟩
  intro x bad
  by_contra no
  have good := not_or.mp no
  obtain ⟨out,chosen,aligned⟩ := eq x
  exact bad (agreement v w label watch _ _ _ _ out chosen aligned
    (not_not.mp good.1) rfl (not_not.mp good.2))

include room in
theorem gap (space : 4*n*(s+1) ≤ 2^h) (ok : v.Honest w) :
    Gap (3*n) (2^a * (2^b * fee h t.length m))
      (tally a fun g => tally b fun r => (witness v w label watch r ⟨g,t⟩).toNat)
      (tally a fun g => tally b fun r => (sim v label watch r ⟨g,t⟩).toNat) := by
  obtain ⟨e,small⟩ := disagreement v w label watch room t space ok
  have bound := Gap.permute (fun x : Tapes a b =>
      witness v w label watch (tape x.2) (oracle t x))
    (fun x => sim v label watch (tape x.2) (oracle t x)) e small
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.card_prod,Cube.card_bits,Cube.card_bits,
    Nat.mul_assoc] at bound
  exact bound

end Uxn.ZK.Proof.Universal.Privacy
