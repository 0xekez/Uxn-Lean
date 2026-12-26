import ZKVM.Proof.Stack.Scan

/-!
Move and duplicate strings with a fixed number of linear scans.
A saved string remains below any temporary workspace used by
another routine.
-/
namespace Uxn.ZK.Proof.Compiler.Routine

variable (i k w : Bits)

def save := reverse.seq (reverse.onStacks (swapKey.trans swapWork))

theorem saved (x : Bits) :
    save.Acts ⟨frame x ++ i,k,w⟩ (8*x.length+8) () ⟨i,k,frame x ++ w⟩ := by
  have second : (reverse.onStacks (swapKey.trans swapWork)).Acts
      ⟨i,frame x.reverse ++ k,w⟩ (4*x.reverse.length+4) () ⟨i,k,frame x.reverse.reverse ++ w⟩ :=
    (reversed k w i x.reverse).onStacks _
  rw [List.reverse_reverse,List.length_reverse] at second
  rw [show 8*x.length+8 = (4*x.length+4)+(4*x.length+4) by omega]
  exact (reversed i k w x).seq second

def load := save.onStacks swapWork

theorem loaded (x : Bits) :
    load.Acts ⟨i,k,frame x ++ w⟩ (8*x.length+8) () ⟨frame x ++ i,k,w⟩ :=
  (saved w k i x).onStacks swapWork

private def both (b : Bool) := (cons b).toKey.seq ((cons b).onStacks swapWork)

private theorem distribute (x y : Bits) :
    (scan both).Acts ⟨frame x ++ i,frame y ++ k,frame y ++ w⟩ (6*x.length+3) ()
      ⟨i,frame (x.reverse ++ y) ++ k,frame (x.reverse ++ y) ++ w⟩ := by
  induction x generalizing y with
  | nil => exact scan_nil _ _ _ _
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 6*(x.length+1)+3 = 2+(2+2)+(6*x.length+3) by omega]
    apply scan_bit (s := ⟨frame x ++ i,frame (b::y) ++ k,frame (b::y) ++ w⟩) _ _ _ _
    · exact (cons_bit k (frame x ++ i) (frame y ++ w) b y).key.seq
        ((cons_bit w (frame (b::y) ++ k) (frame x ++ i) b y).onStacks swapWork)
    · exact ih (b::y)

private def fork :=
  (move fun _ => ((),edits .keep (.push false) (.push false))).seq (scan both)

private theorem forked (x : Bits) :
    fork.Acts ⟨frame x ++ i,k,w⟩ (6*x.length+4) ()
      ⟨i,frame x.reverse ++ k,frame x.reverse ++ w⟩ := by
  have h := distribute i k w x []
  rw [List.append_nil] at h
  rw [show 6*x.length+4 = 1+(6*x.length+3) by omega]
  exact (moved (fun _ => ((),edits .keep (.push false) (.push false)))
    ⟨frame x ++ i,k,w⟩).seq h

def copy := (fork.seq (reverse.onStacks swapKey)).seq
    (reverse.onStacks (swapWork.trans swapKey))

theorem copied (x : Bits) :
    copy.Acts ⟨frame x ++ i,k,w⟩ (14*x.length+12) () ⟨frame x ++ (frame x ++ i),k,w⟩ := by
  have a : (reverse.onStacks swapKey).Acts ⟨i,frame x.reverse ++ k,frame x.reverse ++ w⟩
      (4*x.length+4) () ⟨frame x ++ i,k,frame x.reverse ++ w⟩ := by
    simpa only [List.reverse_reverse,List.length_reverse] using!
      (reversed k i (frame x.reverse ++ w) x.reverse).onStacks swapKey
  have b : (reverse.onStacks (swapWork.trans swapKey)).Acts
      ⟨frame x ++ i,k,frame x.reverse ++ w⟩ (4*x.length+4) () ⟨frame x ++ (frame x ++ i),k,w⟩ := by
    simpa only [List.reverse_reverse,List.length_reverse] using!
      (reversed w (frame x ++ i) k x.reverse).onStacks (swapWork.trans swapKey)
  rw [show 14*x.length+12 = 6*x.length+4+(4*x.length+4)+(4*x.length+4) by omega]
  exact ((forked i k w x).seq a).seq b

end Uxn.ZK.Proof.Compiler.Routine
