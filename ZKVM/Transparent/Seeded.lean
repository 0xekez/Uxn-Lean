import ZKVM.Transparent.Budgets
import ZKVM.Transparent.Binding

/-! The UXN prover draws 3n secret bits per successful invocation.
The privacy bound includes the probability of guessing the seed
and the cost of simulating the independently masked transcript. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Universal
open Proof.Compute (Poly)
open Code (bits)

def charge (B expanded calls leaves : Nat) :=
  penalty B expanded + B*fee leaves (cost B calls B)

theorem advantage :
    ∃ S : Simulator, ∀ (A : Cost.PPT) (n z q l : Nat), Limit n (bound A n) z →
      (∀ r s, (bits ((r,s) : Run × ByteArray)).length ≤ bound A n →
        Queries.budget n r.input r.output ≤ q ∧ 2^(Limits.depth n r.input+4) ≤ l) →
      ∃ k, ∀ m ≥ k,
        Int.natAbs (Game.wins m (real system A n) - Game.wins m (ideal S A n)) * 2^(3*n) ≤
          2^m * charge (bound A n) z q l := by
  obtain ⟨S,ok⟩ := privacy_bound
  refine ⟨S,fun A n z q l lim h => ?_⟩
  obtain ⟨k,p⟩ := ok A n q l h
  obtain ⟨j,s⟩ := expansion A lim
  refine ⟨max k j,fun m hm => ?_⟩
  have first := (s m (by omega)).abs
  have second := p m (by omega)
  rw [charge,Nat.mul_add]
  apply le_trans _ (Nat.add_le_add first second)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  omega

variable (A : Cost.PPT)

theorem polynomial (d : Nat) : Poly id (fun n =>
    let q := range d n (bound A n)
    charge (bound A n) q q (leaves A d n)) := by
  have b : Poly id (bound A) := .power A.degree
  have q := poly A d
  have m := b.mul (b.add q)
  have l : Poly id (leaves A d) :=
    (((Poly.base.add b).add (.const 2)).pow d).mul (.const 16)
  have two : Poly (id : Nat → Nat) (fun _ => 2) := .const 2
  have three : Poly (id : Nat → Nat) (fun _ => 3) := .const 3
  have tree := (two.mul l).mul ((two.mul m).add (two.mul l))
  exact (b.mul (m.add (q.add m))).add
    (b.mul ((three.mul (tree.add (l.mul (m.add l)))).add ((three.mul l).mul m)))

open private grows from ZKVM.Proof.RO.Split in
theorem zeroKnowledge : ZeroKnowledge system := by
  obtain ⟨S,ok⟩ := advantage
  refine ⟨S,fun A j => ?_⟩
  obtain ⟨d,grid⟩ := Limits.padded
  obtain ⟨k,le⟩ := polynomial A d
  refine ⟨max 2 (2^max (2*k+j) 6),fun n hn => ?_⟩
  let q := range d n (bound A n)
  have dims := sized d grid n (bound A n)
  obtain ⟨m₀,hm⟩ := ok A n q q (leaves A d n) (fun a s h => (dims a s h).1)
    fun a s h => ⟨(Nat.le_add_left ..).trans (dims a s h).1,(dims a s h).2⟩
  refine ⟨m₀,fun m large => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (3*n))
  rw [Nat.mul_right_comm]
  apply le_trans (Nat.mul_le_mul_right _ (hm m large))
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.mul_le_mul_right _ (le n))
  have base : id n + 2 ≤ n^2 := by
    have := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
    simp only [id,Nat.pow_two]
    omega
  apply (Nat.mul_le_mul_right (n^j) (Nat.pow_le_pow_left base k)).trans
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact (grows _ n (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))

def impl : Impl := ⟨system,⟨efficient,complete,sound,zeroKnowledge⟩⟩

private theorem price128 {b : Nat} (le : b ≤ 130^6) :
    charge b (2^70) (2^67) (2^51) ≤ 2^210 := by
  have c (x : Nat) : cost b x b ≤ cost (130^6) x (130^6) :=
    Nat.mul_le_mul le (Nat.add_le_add_right le _)
  have e : fee (2^51) (cost b (2^67) b) ≤ fee (2^51) (cost (130^6) (2^67) (130^6)) := by
    have := c (2^67)
    unfold fee
    omega
  have p := Nat.mul_le_mul le (Nat.add_le_add (c (2^70)) (Nat.add_le_add_left (c (2^70)) (2^70)))
  refine (Nat.add_le_add p (Nat.mul_le_mul le e)).trans ?_
  decide

set_option exponentiation.threshold 512 in
theorem privacy128 :
    ∃ S : Simulator, ∀ A : Cost.PPT, A.degree ≤ 6 → ∃ k, ∀ m ≥ k,
      Int.natAbs (Game.wins m (real impl.val A 128) - Game.wins m (ideal S A 128)) *
        2^174 ≤ 2^m := by
  obtain ⟨S,ok⟩ := advantage
  refine ⟨S,fun A d => ?_⟩
  have base := Queries.size128 d
  have lim : Limit 128 (bound A 128) (2^70) := fun a s le =>
    (Nat.add_le_add (length128 d a s le) (base a s le).1).trans (by decide)
  obtain ⟨k,h⟩ := ok A 128 (2^70) (2^67) (2^51) lim base
  refine ⟨k,fun m hm => ?_⟩
  have le := (h m hm).trans (Nat.mul_le_mul_left _ (price128 (Queries.turns d)))
  rw [show (3*128 : Nat) = 174+210 from rfl,Nat.pow_add,← Nat.mul_assoc] at le
  exact Nat.le_of_mul_le_mul_right le (Nat.two_pow_pos _)

end Uxn.ZK.Transparent.Expanded
