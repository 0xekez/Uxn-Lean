import ZKVM.Proof.Universal.Privacy.Distance

/-!
The largest transcript and both tape intervals must grow polynomially
on every chooser's output. The chooser supplies unary T in a Run, so
this step charges the domain size to n and T without imposing any
polynomial bound on T for a separately chosen public statement.
-/
namespace Uxn.ZK.Proof.Universal.Family
open Uxn.ZK.Proof.Privacy (Poly)
open Uxn.ZK.Proof.Privacy.Poly (lift const security ticks steps header)

variable {W : Type} {front : Front W}
    (f : Family front) (a w : Cost.PPT)

def Padded := ∃ d : Nat, ∀ n x y, 2^(f.task n x y).height ≤ (n+x.steps+2)^d

private theorem cost (padded : f.Padded) :
    Poly a (fun n r s => f.charge w n r s (Protocol.ticks a n) + f.need n r) := by
  obtain ⟨d,len⟩ := padded
  have rows : Poly a (fun n r _ => 2^(f.task n r.input r.output).height) :=
    (((security.add steps).add (const 2)).pow d).mono fun n r _ => len n r.input r.output
  have leaves : Poly a (fun n r _ => 2^((f.task n r.input r.output).height+4)) :=
    (rows.mul (const 16)).mono fun _ _ _ => by rw [pow_add]; exact le_rfl
  have nodes : Poly a (fun n r _ =>
      RO.Merkle.nodeCount ((f.task n r.input r.output).height+4)) := by
    refine (leaves.mul (const 2)).mono ?_
    intro n r _
    rw [← pow_succ]
    exact (Nat.le_succ _).trans (RO.Merkle.count_eq _).le
  have width := lift (a := a) (Fri.Budget.fieldWidth f.capacity f.height)
  have cols := lift (a := a) f.cols
  have slots := lift (a := a) f.slots
  have bound := lift (a := a) (f.succinct f.simulation)
  have calls : Poly a (fun n r s => f.calls w n r s) :=
    (((header a).add (((const 9).mul bound).add (const 1))).add (const 2)).pow w.degree
  have fee := (nodes.mul (((const 2).mul ticks).add nodes)).add
    (leaves.mul (ticks.add leaves))
  have loss := ((const 3).mul fee).add (((const 3).mul leaves).mul calls)
  have headers := (security (a := a)).add ((const 2).mul security)
  have scalar : Poly a (fun n r _ =>
      let i := f.task n r.input r.output
      Privacy.width n (scalarExtra n i.capacity i.height)) := by
    refine (headers.add width).mono ?_
    intro n r _
    simp only [Privacy.width,scalarExtra]
    omega
  have mix : Poly a (fun n r _ =>
      let i := f.task n r.input r.output
      Privacy.mixBits n i.capacity i.height (i.base+i.aux) i.slots) := by
    refine (headers.add (width.mul (cols.add (slots.mul (const 2))))).mono ?_
    intro n r _
    simp only [Privacy.mixBits,Geometry.mixExtra,Interleave.extra]
    omega
  have tree := nodes.mul ((const 3).mul security)
  have second := ((const 0).add tree).add scalar
  have third := (second.add tree).add scalar
  have oracle := (third.add tree).add mix
  have masks := (((cols.add slots).add (const 2)).mul rows).mul width
  have salts := ((const 3).mul leaves).mul ((const 3).mul security)
  exact loss.add (oracle.add ((masks.add salts).add mix))

theorem charge_le (n : Nat) (r : Run) (saved : ByteArray) {i j : Nat} (le : i ≤ j) :
    f.charge w n r saved i ≤ f.charge w n r saved j :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)))) _

theorem privateView (space : f.Space) (padded : f.Padded) :
    Private front (f.argument f.simulation) := by
  intro a w
  obtain ⟨e,h⟩ := f.cost a w padded
  refine ⟨e,2,fun n hn => ⟨n^e,?_⟩⟩
  intro r saved small t len s u v hu hv
  have le := h n hn r saved small
  have req := (Nat.le_add_left ..).trans le
  have fee := (f.charge_le w n r saved len).trans ((Nat.le_add_right ..).trans le)
  have gap := f.distance w n r saved s space t (req.trans hu) (req.trans hv)
  exact Uniform.Gap.weaken gap (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fee))

end Uxn.ZK.Proof.Universal.Family
