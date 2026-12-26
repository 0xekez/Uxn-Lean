import ZKVM.Proof.OracleChecker.Replay

/-! The algebraic tests access short replies and extra widths by
index. A commitment's public field is a stream, as it can contain
the entire statement. -/
namespace Uxn.ZK.Proof.Checking
open Compiler Compute Decoding Uxn.ZK.Proof.Stream Protocol

structure Piece {I : Type} (e : Source I) (u : Env I) (m : I → Message) : Prop where
  data : Stream.Produces e (fun i => (m i).commit.data)
  extra : Count u (fun i => (m i).commit.extra)
  reply : Computes u (fun i => (m i).reply)

structure Messages {I : Type} (e : Source I) (u : Env I) (ms : I → Prefix) : Prop where
  length : Count u (fun i => (ms i).length)
  read : ∀ ⦃J : Type⦄ ⦃a : Source J⦄ ⦃z : Env J⦄ (f : J → I)
    (j : (i : J) → Fin (ms (f i)).length), Link e a f → Params a z → Access u z f →
    Count z (fun i => (j i).val) → Piece a z (fun i => (ms (f i)).get (j i))

variable {I J : Type} {e : Source I} {u : Env I} {a : Source J} {z : Env J}
    {ms : I → Prefix} {f : J → I} {m : I → Message}

theorem Messages.pull (h : Messages e u ms) (l : Link e a f) (b : Access u z f) :
    Messages a z (fun i => ms (f i)) := by
  refine ⟨h.length.pull b,?_⟩
  intro K d w g j r q c t
  exact h.read (f ∘ g) j (l.trans r) q (b.trans c) t

theorem Messages.atIndex (h : Messages e u ms) (q : Params e u)
    (j : (i : I) → Fin (ms i).length) (idx : Count u (fun i => (j i).val)) :
    Piece e u (fun i => (ms i).get (j i)) :=
  h.read id j (Link.id _) q (Access.id _) idx

theorem messages {xs : I → List Raw} {label : I → Bits}
    (l : Stream.Produces e label) (cs : Catalog u raw.view xs)
    (same : ∀ i, (ms i).map Message.commit = (xs i).map (restore (label i)))
    (data : Computes u (fun i => replies (ms i))) : Messages e u ms := by
  have eq (i : I) : (ms i).length = (xs i).length := by
    simpa using congrArg List.length (same i)
  have len : Count u (fun i => (ms i).length) := by simp only [eq]; exact cs.length
  have list : Catalog u id (fun i => (ms i).map Message.reply) :=
    .ofView ((show Count u (fun i => ((ms i).map Message.reply).length) by
      simpa using len).pair data)
  refine ⟨len,?_⟩
  intro K d w g j h p k num
  have lt (i : K) : (j i).val < (xs (g i)).length := (eq (g i)) ▸ (j i).isLt
  have bound (i : K) : (j i).val < ((ms (g i)).map Message.reply).length := by
    rw [List.length_map]
    exact (j i).isLt
  have c := cs.read g (fun i => ⟨_,lt i⟩) k num
  have r := list.read g (fun i => ⟨_,bound i⟩) k num
  have t := written p (l.pull h) c
  have head (i : K) : ((ms (g i)).get (j i)).commit =
      restore (label (g i)) ((xs (g i)).get ⟨_,lt i⟩) := by
    have hit := congrArg (fun s => s[(j i).val]?) (same (g i))
    simpa [List.getElem?_map,List.getElem?_eq_getElem (j i).isLt,
      List.getElem?_eq_getElem (lt i)] using hit
  refine ⟨t.data.congr (fun i => ?_),c.first.congr (fun i => ?_),r.congr (fun i => ?_)⟩
  · rw [head]
  · dsimp only; rw [head]; rfl
  · simp

end Uxn.ZK.Proof.Checking
