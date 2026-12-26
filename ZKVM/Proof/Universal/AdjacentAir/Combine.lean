import ZKVM.Proof.Universal.AdjacentAir

/-! Independent blocks may share any columns of the same matrix.
Combining layouts concatenates the checks and links while retaining
one copy of each public selector. -/
namespace Uxn.ZK.Proof.Universal.AdjacentAir
open Cpu.Air Polynomial
variable {K : Type} [Field K] {k c h l m : Nat}

def Port.append (a : Port K k l) (b : Port K k m) : Port K k (l+m) where
  run r := Fin.append (a.run r) (b.run r)
  degree d p low := by
    obtain ⟨ps,hp,ep⟩ := a.degree d p low
    obtain ⟨qs,hq,eq⟩ := b.degree d p low
    refine ⟨Fin.append ps qs,?_,?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hp i
      | right i => rw [Fin.append_right]; exact hq i
    · intro x
      rw [ep,eq]
      funext i
      cases i using Fin.addCases <;> simp [Fin.append_left,Fin.append_right]

private theorem append_eq {R : Type} {u a : Lane R l} {v b : Lane R m} :
    Fin.append u v = Fin.append a b ↔ u = a ∧ v = b := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (i.castAdd m),
      funext fun i => by simpa using congrFun h (i.natAdd l)⟩
  · rintro ⟨rfl,rfl⟩; rfl

namespace Layout

def combine (a : Layout c h k l) (b : Layout c h k m) : Layout c h k (l+m) where
  body := a.body.append b.body
  entry := a.entry.append b.entry
  exit := a.exit.append b.exit
  input := a.input.append b.input
  output := a.output.append b.output

theorem combine_valid (a : Layout c h k l) (b : Layout c h k m) (v : Matrix c h k) :
    (a.combine b).air.Valid v ↔ a.air.Valid v ∧ b.air.Valid v := by
  simp only [valid_iff,Sequential,combine,Block.append,Port.append,vanish_append,
    append_eq,forall_and]
  exact ⟨fun ⟨⟨r,s⟩,⟨x,y⟩,⟨z,w⟩,u,t⟩ => ⟨⟨r,x,z,u⟩,s,y,w,t⟩,
    fun ⟨⟨r,x,z,u⟩,s,y,w,t⟩ => ⟨⟨r,s⟩,⟨x,y⟩,⟨z,w⟩,u,t⟩⟩

end Layout
end Uxn.ZK.Proof.Universal.AdjacentAir
