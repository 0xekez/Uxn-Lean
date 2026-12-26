import ZKVM.Proof.Universal.Checker.Cell
import ZKVM.Proof.FoldChecker.Verifier

/-! A sample performs one local application check and one interpolation
per layer. Only the application receives the three older messages. -/
namespace Uxn.ZK.Proof.Universal.Checker
open Geometry Proximity Protocol Compute Decoding Checking Uxn.ZK.Proof.Stream
open Arithmetic (Value)

variable {I J : Type} {u : Env I} {e : Source I} {n c h k l s j : I → Nat}
    {m : I → Message} {ms : I → Prefix} {ps : I → List Packet}

def Local (e : Source I) (u : Env I)
    (v : (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i)) :=
  ∀ {J : Type} {d : Source J} {w : Env J} (g : J → I)
    (x : (i : J) → Point (h (g i))) (y : (i : J) → Scalar (c (g i)) (h (g i)))
    (older : J → Prefix) (ps : J → List Packet),
    Link e d g → Params d w → Compute.Access u w g →
    Messages d w older → (∀ i, (older i).length = 3) → Catalog w packet.view ps →
    Computes w (fun i => List.ofFn (x i)) →
    Value w (fun i => FieldAt (c (g i)) (h (g i))) y →
    Flag d (fun i => checkLocal (v (g i)).plan (older i) (Fri.openings ((ps i).map Packet.answer))
      (x i) (y i))

variable {v : (i : I) → Circuit (n i) (c i) (h i) (k i) (l i) (s i)}

theorem Local.pull {d : Source J} {w : Env J} {g : J → I}
    (t : Local e u v) (link : Link e d g) (a : Compute.Access u w g) :
    Local d w (fun i => v (g i)) :=
  fun f x y older ps b q k => t (g ∘ f) x y older ps (link.trans b) q (a.trans k)

theorem older (a : Messages e u ms) (idx : Count u j) :
    Messages e u (fun i => (ms i).drop (j i)) := by
  refine ⟨(a.length.sub idx).congr (fun _ => by simp only [List.length_drop]),?_⟩
  intro K d w g t link q access pos
  have lt (i : K) : j (g i)+(t i).val < (ms (g i)).length := by
    have bound := (t i).isLt
    simp only [List.length_drop] at bound
    omega
  have piece := a.read g (fun i => ⟨_,lt i⟩) link q access ((idx.pull access).add pos)
  simp only [List.get_eq_getElem,List.getElem_drop] at piece ⊢
  exact piece

theorem below {x : (i : I) → Point (h i)} (level : Count u h) (idx : Count u j)
    (le : ∀ i, j i ≤ h i+1) (addr : Computes u (fun i => List.ofFn (x i))) :
    Computes u (fun i => List.ofFn (down (le i) (x i))) := by
  refine (addr.drop (level.succ.sub idx)).congr fun i => ?_
  apply List.ext_getElem
  · simp only [List.length_drop,List.length_ofFn]
    have := le i
    omega
  · intro t lt₁ lt₂
    simp only [List.getElem_drop,List.getElem_ofFn]
    rfl

theorem probe (q : Params e u) (pc : Count u c) (ph : Count u h) (t : Local e u v)
    (terminal : Value u (fun i => FieldAt (c i) (h i))
      (fun i => Fri.read (FieldAt (c i) (h i)) (m i).commit.data))
    (rest : Messages e u ms) (len : ∀ i, (ms i).length = 3+(h i+1))
    (data : Catalog u packet.view ps) {x : (i : I) → Point (h i)}
    (addr : Computes u (fun i => List.ofFn (x i))) :
    Flag e (fun i => (v i).plan.probe (m i).commit (Fri.cached _ (ms i)) ((ms i).drop (h i+1))
      (Fri.openings ((ps i).map Packet.answer)) (x i)) := by
  have ready := Arithmetic.field pc (Count.const u 0) ph.succ.succ
  have present := readCell (m := fun i => (m i).commit) ready terminal data ph.succ addr
  have olderLen (i : I) : ((ms i).drop (h i+1)).length = 3 := by
    rw [List.length_drop,len]; omega
  have app := t id x _ _ ps (Link.id _) q (Compute.Access.id _) (older rest ph.succ)
    olderLen data addr present.value
  let test := fun i (j : Fin (h i+1)) => atLevel (v i).plan (m i).commit
    (Fri.openings ((ps i).map Packet.answer)) j.isLt (down j.isLt.le (x i))
    (Fri.cached _ (ms i) j.val)
  have all : Flag e (fun i => (List.finRange _).all (test i)) := by
    refine q.all ph.succ test ?_
    intro K d w g j link r access idx
    have lt (i : K) : (j i).val < (ms (g i)).length := by
      rw [len]
      have := (j i).isLt
      omega
    have message := rest.read g (fun i => ⟨_,lt i⟩) link r access idx
    have scalar : Value w (fun i => FieldAt (c (g i)) (h (g i)))
        (fun i => Fri.cached _ (ms (g i)) (j i).val) := by
      refine (Value.read (ready.pull access).width message.reply).eq fun i => ?_
      simp only [← Fri.scalars_eq,Fri.scalars,List.getElem?_eq_getElem (lt i),Option.map_some,
        Option.getD_some]
      rfl
    have low := below (ph.pull access) idx (fun i => (j i).isLt.le) (addr.pull access)
    exact r.get (level (m := fun i => (m (g i)).commit) (fun i => v (g i))
      (pc.pull access) (ph.pull access) (terminal.pull access) (data.pull access) idx
      (fun i => (j i).isLt) low scalar)
  refine (Flag.binary (Flag.binary all (q.get present.live) (· && ·)) app (· && ·)).congr ?_
  exact fun i => congrArg (fun b => [b]) (probe_eq _ (follows (v i)) _ _ _ _ _)

end Uxn.ZK.Proof.Universal.Checker
