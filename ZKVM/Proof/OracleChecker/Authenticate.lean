import ZKVM.Proof.OracleChecker.Walk

/-! Authenticate a supplied opening. No assumption that the leaf or
siblings were ever part of an honest tree is used here. -/
namespace Uxn.ZK.Proof.Checking
open Compiler Compute Decoding Uxn.ZK.Proof.Stream Protocol RO.Merkle

variable {I : Type} {u : Env I} {e : Source I} {p : I → Packet} {n : I → Nat}

theorem branch {s x : I → Bits} {b : I → Bool} (bit : Flag e b)
    (val : Stream.Produces e x) (other : Stream.Produces e s) :
    Stream.Produces e (fun i => (RO.Merkle.join (b i) (x i) (s i)).encode) := by
  apply bit.cases
  · refine (((other.sized.append val).cons true).on _).congr fun i => ?_
    rw [i.property]
    rfl
  · refine (((val.sized.append other).cons true).on _).congr fun i => ?_
    rw [i.property]
    rfl

theorem authenticate (g : I → Oracle) (q : Params e u) (width : Counter e n)
    (data : Computes u (fun i => packet.view (p i))) :
    Calls e .readOnly g (fun i => (walk (n i) (p i).tree (p i).index (p i).path (g i)).1)
      (fun i => (walk (n i) (p i).tree (p i).index (p i).path (g i)).2) := by
  have a := opened data
  let st := fun i j => ascend (n i) (p i) (g i) j
  have first : Calls e .readOnly g (fun i => (st i (p i).height).1)
      (fun i => (st i (p i).height).2) := by
    have x := q.get (sibling a a.height (fun _ => le_rfl))
    refine (Calls.hash (node := fun i => .leaf (((parts (p i).path).drop (p i).height).headD []))
      .readOnly g width (q.counter a.tree) (x.cons false)).congr
        (fun _ => ?_) (fun _ => ?_) <;> simp only [st,last]
  refine first.bind ?_
  intro J d f l start
  have goal : Calls d .readOnly (fun i => (st (f i) (p (f i)).height).2)
      (fun i => (st (f i) 0).1) (fun i => (st (f i) 0).2) := by
    refine Calls.down ((q.counter a.height).pull l)
      (fun i j _ => (st (f i) j).1) (fun i j _ => (st (f i) j).2) start
      ⟨_,Fits.small (width.pull l).poly,fun _ _ _ => (roll_size ..).le⟩ ?_
    intro K r v t link idx lt prev
    have origin := l.trans link
    obtain ⟨z,sub,access,pos⟩ := (q.pull origin).more idx
    have h := opened (data.pull ((Access.map u _).trans access))
    have sib := sub.get (sibling h pos fun k => (lt k).le)
    have side := sub.get ((h.index.drop pos).head (fun o => o.getD false))
    let y := fun i => p (f (v i))
    let node := fun i => RO.Merkle.join (((List.ofFn (y i).index).drop (t i)).headD false)
      (st (f (v i)) (t i+1)).1 (((parts (y i).path).drop (t i)).headD [])
    refine (Calls.hash (node := node) .readOnly _ (width.pull origin)
      (sub.counter h.tree) (branch (side.congr (fun _ => by simp only [List.headD_eq_head?_getD]; rfl)) prev sib)).congr ?_ ?_
    · intro i
      exact congrArg Prod.fst (next _ _ _ _ (lt i)).symm
    · intro i
      exact congrArg Prod.snd (next _ _ _ _ (lt i)).symm
  exact goal.congr (fun _ => congrArg Prod.fst (zero ..)) (fun _ => congrArg Prod.snd (zero ..))

end Uxn.ZK.Proof.Checking
