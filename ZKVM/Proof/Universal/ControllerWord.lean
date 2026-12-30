import ZKVM.Proof.FixedMachine.Register
import ZKVM.Proof.Universal.ControllerBase
import ZKVM.Proof.Universal.ControllerPorts
import ZKVM.Proof.Universal.Cpu.PageMachine

/-! Interleave the six clock-width lanes with the constant-size word.
Each of the two links, the adder carries and the remaining fields has a
fixed location relative to the block immediately preceding it. -/
namespace Uxn.ZK.Proof.Universal.Controller.Compact
open Cpu.Air Cpu.PageUnit Proximity Cpu.WitnessBits Controller.Grid
variable {R : Type} {d : Nat}

def assemble (w : HostCols R 0) (i j a b p q : Lane R d) : List R :=
  [w.enabled] ++ ((List.ofFn (Link.layout.symm w.now) ++ (List.ofFn i ++ List.ofFn j)) ++
  (List.ofFn w.payload ++ ([w.final] ++
  (((List.ofFn a ++ List.ofFn b) ++ List.ofFn (Advice.layout.symm w.advice)) ++
  (List.ofFn w.weights ++ ((List.ofFn (Link.layout.symm w.out.next) ++
  (List.ofFn p ++ List.ofFn q)) ++ (List.ofFn w.out.write ++ [w.out.query])))))))

private theorem scalar (v : R) : List.ofFn (fun _ : Fin 1 => v) = [v] := rfl

private theorem work_list (v : Work R d) :
    List.ofFn (Work.layout.symm v) =
    [v.arg,v.stdin,v.done] ++ (List.ofFn v.index ++ List.ofFn v.offset) := by
  change List.ofFn (Fin.append (fun _ : Fin 1 => v.arg) (Fin.append (fun _ : Fin 1 => v.stdin)
    (Fin.append (fun _ : Fin 1 => v.done) (Fin.append v.index v.offset)))) = _
  simp only [words_append,scalar]
  rfl

private theorem phase_list (v : Phase R d) :
    List.ofFn (Phase.layout.symm v) =
    [v.reset,v.eval,v.deliver,v.poll,v.stopped] ++
    (List.ofFn v.value ++ (List.ofFn v.kind ++ List.ofFn (Work.layout.symm v.work))) := by
  change List.ofFn (Fin.append (fun _ : Fin 1 => v.reset)
    (Fin.append (fun _ : Fin 1 => v.eval) (Fin.append (fun _ : Fin 1 => v.deliver)
    (Fin.append (fun _ : Fin 1 => v.poll) (Fin.append (fun _ : Fin 1 => v.stopped)
    (Fin.append v.value (Fin.append v.kind (Work.layout.symm v.work)))))))) = _
  simp only [words_append,scalar]
  rfl

private theorem link_list (v : Link R d) :
    List.ofFn (Link.layout.symm v) =
    List.ofFn (Cpu.Registers.layout.symm v.regs) ++ ([v.eof] ++
      List.ofFn (Phase.layout.symm v.phase)) := by
  change List.ofFn (Fin.append (Cpu.Registers.layout.symm v.regs)
    (Fin.append (fun _ : Fin 1 => v.eof) (Phase.layout.symm v.phase))) = _
  simp only [words_append,scalar]

private theorem link_words (s : Link R d) :
    List.ofFn (Link.layout.symm s) =
    List.ofFn (Link.layout.symm (link s)) ++
      (List.ofFn s.phase.work.index ++ List.ofFn s.phase.work.offset) := by
  simp only [link_list,phase_list,work_list,link,phase,work,List.ofFn_zero,
    List.append_nil,List.append_assoc]

private theorem cast_words {n m : Nat} (e : n = m) (t : Lane R m) :
    List.ofFn ((Equiv.arrowCongr (finCongr e) (Equiv.refl R)).symm t) = List.ofFn t := by
  subst m
  rfl

private theorem advice_list (s : Advice R d) :
    List.ofFn (Advice.layout.symm s) = (List.ofFn s.index ++ List.ofFn s.offset) ++
    (List.ofFn s.vector ++ (List.ofFn s.newVector ++ (List.ofFn s.status ++ List.ofFn s.payload))) := by
  change List.ofFn ((Equiv.arrowCongr (finCongr (show 2*d+48 = d+d+48 by omega))
    (Equiv.refl R)).symm (Fin.append (Fin.append s.index s.offset)
    (Fin.append s.vector (Fin.append s.newVector (Fin.append s.status s.payload))))) = _
  rw [cast_words]
  simp only [words_append]

private theorem advice_words (s : Advice R d) :
    List.ofFn (Advice.layout.symm s) = (List.ofFn s.index ++ List.ofFn s.offset) ++
      List.ofFn (Advice.layout.symm (advice s)) := by
  simp only [advice_list,advice,List.ofFn_zero,List.nil_append]

private theorem words_pair {m n : Nat} {A B : Type} (a : Cpu.Layout R m A) (b : Cpu.Layout R n B)
    (p : A × B) : List.ofFn ((Cpu.Layout.pair a b).symm p) =
    List.ofFn (a.symm p.1) ++ List.ofFn (b.symm p.2) :=
  words_append (a.symm p.1) (b.symm p.2)

private theorem word_word {n : Nat} (w : Lane R n) :
    List.ofFn ((Cpu.Layout.word n).symm w) = List.ofFn w := rfl

private theorem word_scalar (r : R) :
    List.ofFn (Cpu.Layout.scalar.symm r) = [r] := rfl

private theorem result_list (v : Result R d) :
    List.ofFn (Result.layout.symm v) = List.ofFn (Link.layout.symm v.next) ++
    (List.ofFn v.write ++ [v.query]) := by
  simp only [Result.layout,Equiv.symm_trans,Equiv.trans_apply,Equiv.symm_mk,Equiv.coe_fn_mk,
    words_pair,word_word,word_scalar]

theorem words (w : HostCols R d) :
    List.ofFn (HostCols.layout.symm w) =
    assemble (strip w) w.now.phase.work.index w.now.phase.work.offset
      w.advice.index w.advice.offset w.out.next.phase.work.index w.out.next.phase.work.offset := by
  delta HostCols.layout HostCols.width
  simp only [Equiv.symm_trans,Equiv.trans_apply,Equiv.symm_mk,
    Equiv.coe_fn_mk,words_pair,word_word,word_scalar,result_list]
  rw [link_words w.now,link_words w.out.next,advice_words]
  rfl

def register : Register (HostCols B 0) where
  put w := List.ofFn fun j => Binary.base.encode.symm (HostCols.layout.symm w j) (0 : Fin 1)
  width := 298
  short _ := List.length_ofFn.le
  inj := by
    intro a b eq
    apply HostCols.layout.symm.injective
    funext j
    apply Binary.base.encode.symm.injective
    funext k
    rw [show k = (0 : Fin 1) from Fin.eq_zero (show Fin 1 from k)]
    exact congrFun (List.ofFn_injective eq) j

def record (x : PublicInput) (u : Frame) (en : Bool) : Bits :=
  key (device u) ++ register.put (small x u en)

theorem record_width (x : PublicInput) (u : Frame) (en : Bool) :
    (record x u en).length = 525 := by
  rw [record,List.length_append,key_length,register,List.length_ofFn]
  rfl

theorem same_arm {x y : PublicInput} {u v : Frame} {p q : Bool}
    (eq : small x u p = small y v q) : choice x u p = choice y v q := by
  have h : (Guard.pick (armIndex (choice x u p)) : Lane B 17) =
    Guard.pick (armIndex (choice y v q)) := congrArg HostCols.weights eq
  have e : armIndex (choice x u p) = armIndex (choice y v q) := by
    by_contra ne
    have z := congrFun h (armIndex (choice x u p))
    simp [Guard.pick,ne] at z
  rw [← armIndex_eq (choice x u p),e,armIndex_eq]

end Uxn.ZK.Proof.Universal.Controller.Compact
