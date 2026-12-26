import ZKVM.Proof.Universal.GateMachine.Terms
import ZKVM.Proof.Universal.Producer.Family

/-! One scalar proof handles all roles. The verifier streams the public
ROM. The producer already has its size bound and can hold it on the
short tape, materialize both adjacent rows, and evaluate the entire
coset by one local pass after the permutation. -/
namespace Uxn.ZK.Proof.Universal.Processor
open Compute Arithmetic GateMachine Geometry Uxn.ZK.Proof.Stream
variable {p : Processor}

theorem Residuals.layout (ok : p.Residuals) : p.family.Layout := by
  intro I e u n x y head out q _ cap height cols _ _
  constructor
  · intro J b w g j _ r a idx
    exact r.get (PublicData.slots (j := j) (height.pull a) idx)
  intro J b w g j α z t l r link sub acc idx alpha mix point left right
  let c := fun i => p.cap (n (g i)) (x (g i)) (y (g i))
  let h := fun i => Limits.depth (n (g i)) (x (g i))
  have site : Site w c h j t := ⟨cap.pull acc,height.pull acc,idx,point⟩
  obtain ⟨_,v,a,known⟩ := cacheTerms (y := y ∘ g) sub (head.pull link) (out.pull link)
    site.capacity site.height alpha (fun _ => Limits.cells ..)
  obtain ⟨_,s,d,boot⟩ := bootKnown (x := x ∘ g) v (site.pull a)
    (head.rom.pull link) known.empty
  have test := ok (n := n ∘ g) (x := x ∘ g) (y := y ∘ g) (site.pull (a.trans d))
    (known.pull d) (cols.pull (acc.trans (a.trans d))) boot
  have data := test l r (left.pull (a.trans d)) (right.pull (a.trans d))
  exact s.get (data.horner (site.ready.pull (a.trans d)) (mix.pull (a.trans d)))

theorem Residuals.streams (ok : p.Residuals) : p.family.GateStreams := by
  intro I e u n x y head out dims valid J b w g j α z link sub acc idx alpha mix t m data
  let c := fun i => p.cap (n (g i)) (x (g i)) (y (g i))
  let h := fun i => Limits.depth (n (g i)) (x (g i))
  have d := dims.pull link sub acc
  have shifts := PublicData.slots (j := j) d.height idx
  obtain ⟨_,v,a,known⟩ := cacheTerms (y := y ∘ g) sub (head.pull link) (out.pull link)
    d.capacity d.height alpha (fun _ => Limits.cells ..)
  have size : Poly b.scale (fun i => (Code.bits (x (g i)).rom).length) := by
    refine (Poly.const (9*0xff00+1)).mono ?_
    intro i
    rw [Sources.array_size]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (valid _)) _
  obtain ⟨_,q,r,rom⟩ := v.extend (head.rom.pull link) size
  have pair := Batch.Table.neighbour data sub shifts
  refine Batch.Table.map pair q ?_
  intro L f y' row k addr both
  have access := (a.trans r).trans k
  have field := d.ready.pull access
  have point := ((d.space.pull access).point field.width addr).add ((d.offset t).pull access)
  have site : Site f (c ∘ y') (h ∘ y') (fun i => j (y' i)) _ :=
    ⟨d.capacity.pull access,d.height.pull access,idx.pull access,point⟩
  have info := known.pull (r.trans k)
  have boot := bootShort (x := x ∘ g ∘ y') site (rom.pull k) info.empty
  have test := ok (n := n ∘ g ∘ y') (x := x ∘ g ∘ y') (y := y ∘ g ∘ y')
    site info (d.base.pull access) boot
  have num := (d.base.add d.aux).pull access
  have result := test (fun i k => m (y' i) k (row i))
    (fun i k => m (y' i) k (Proximity.Cube.flip (Adjacent.slots _ (j (y' i))) (row i)))
    (Batch.known num both.first) (Batch.known num both.second)
  exact result.horner field (mix.pull access)

end Uxn.ZK.Proof.Universal.Processor
