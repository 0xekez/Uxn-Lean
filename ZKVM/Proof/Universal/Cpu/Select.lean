import ZKVM.Proof.Universal.Cpu.Tests
import Mathlib.Tactic.FinCases

namespace Uxn.ZK.Proof.Universal.Cpu.Select
open Air Proximity
variable {R : Type}

structure Columns (R : Type) where
  decode : Decode.Columns R
  tests : Tests.Columns R
  enabled : Shape → R

def honest (f : Binary) (b : Window) : Columns f.K :=
  ⟨Decode.honest f.K (b 0),Tests.honest f.K b,Shape.single f.K (shape b (Instruction.ofByte (b 0)))⟩

def cond [CommRing R] (t : Tests.Columns R) (s : Bool) : R :=
  Tests.read t (.inl (if s then 2 else 1))

def req [CommRing R] (short : R) (u : Decode.Columns R) (t : Tests.Columns R) : Shape → List R
  | .ordinary op s =>
    [Decode.primary u (Decode.code op)-1,short-liftBit s] ++
      if op = .deo then [1] else if op = .jcn then [cond t s - 1] else []
  | .jcnTaken s => [Decode.primary u (Decode.code .jcn)-1,short-liftBit s,cond t s]
  | .deo s d => [Decode.primary u (Decode.code .deo)-1,short-liftBit s] ++ Tests.deviceReq t s d
  | .brk => [Decode.secondary u 0 - 1]
  | .jci taken => [Decode.secondary u 1 - 1,Tests.read t (.inl 0) - liftBit (!taken)]
  | .jmi => [Decode.secondary u 2 - 1]
  | .jsi => [Decode.secondary u 3 - 1]
  | .literal s =>
    [Decode.secondary u (if s then 5 else 4) + Decode.secondary u (if s then 7 else 6) - 1]

def residuals [CommRing R] (b : Tests.Bytes R) (w : Columns R) :=
  Decode.residuals (b 0) w.decode ++ Tests.residuals b w.tests ++
    Shape.residuals (req (b 0 5) w.decode w.tests) w.enabled

private theorem cons [Zero R] (x : R) (xs : List R) :
    Vanish (x :: xs) ↔ x = 0 ∧ Vanish xs := List.forall_mem_cons

private theorem nil [Zero R] : Vanish ([] : List R) := by simp [Vanish]

private theorem conditions [Field R] (b : Window) (s : Bool) :
    cond (Tests.honest R b) s = if b (if s then 3 else 2) = 0 then 1 else 0 := by
  cases s <;> rw [cond,Tests.read_honest] <;> rfl

private theorem shape_normal (b : Window) (op : Op) (m : Mode) :
    shape b (.normal op m) =
      if op = .deo then .deo m.short (device (Tests.effective b m.short))
      else if op = .jcn ∧ b (if m.short then 3 else 2) ≠ 0 then .jcnTaken m.short
      else .ordinary op m.short := by
  cases op <;> simp [shape,Tests.effective]

private theorem selected_ordinary [Field R] (b : Window) (op : Op)
    (h : Decode.low (b 0) = Decode.code op) (s : Shape) :
    Vanish (req (bits R (b 0) 5) (Decode.honest R (b 0)) (Tests.honest R b) s) ↔
    s = shape b (.normal op (Decode.mode (b 0))) := by
  have prim (o : Op) : Decode.primary (Decode.honest R (b 0)) (Decode.code o) - 1 = 0 ↔
      o = op := by
    rw [Decode.primary_honest,h,sub_eq_zero]
    split
    · rename_i e
      exact iff_of_true rfl (Decode.code_injective e.symm)
    · rename_i e
      exact iff_of_false zero_ne_one (fun eq => e (congrArg _ eq.symm))
  have sec (i : BitVec 3) : Decode.secondary (Decode.honest R (b 0)) i = 0 := by
    rw [Decode.secondary_honest,h,if_neg (fun e => Decode.code_ne_zero _ e.1)]
  have sh (t : Bool) : bits R (b 0) 5 - liftBit t = 0 ↔ t = (Decode.mode (b 0)).short := by
    rw [sub_eq_zero,bits,lift_injective.eq_iff,eq_comm]
    rfl
  rw [shape_normal]
  cases s with
  | ordinary o s =>
    simp only [req,vanish_append,cons,prim,sh,nil,and_true]
    by_cases e : o = op
    · subst o
      by_cases eq : s = (Decode.mode (b 0)).short
      · subst s
        by_cases de : op = .deo
        · simp [de,cons]
        by_cases jc : op = .jcn
        · simp [jc,cons,nil,conditions,sub_eq_zero]
        · simp [de,jc,nil]
      · split_ifs <;> simp [eq]
    · split_ifs <;> simp [e]
  | deo s d =>
    simp only [req,vanish_append,cons,prim,sh,nil,and_true,Tests.device_ok]
    by_cases e : op = .deo
    · by_cases z : s = (Decode.mode (b 0)).short <;> simp [e,z]
    · rw [if_neg e]
      split_ifs <;> simp [Ne.symm e]
  | jcnTaken s =>
    simp only [req,cons,prim,sh,nil,and_true,conditions]
    by_cases e : op = .jcn
    · subst op
      by_cases z : s = (Decode.mode (b 0)).short
      · subst s
        by_cases c : b (if (Decode.mode (b 0)).short then 3 else 2) = 0
        · rw [if_pos c,if_neg (by decide),if_neg (fun h => h.2 c)]
          simp
        · rw [if_neg c,if_neg (by decide),if_pos ⟨rfl,c⟩]
          simp
      · split_ifs <;> simp [z]
    · simp only [e,Ne.symm e,false_and,if_false]
      split_ifs <;> simp
  | _ => simp [req,sec,cons]; split_ifs <;> simp

private theorem selected_special [Field R] (b : Window) (i : BitVec 3)
    (h : Decode.low (b 0) = 0 ∧ Decode.high (b 0) = i) (s : Shape) :
    Vanish (req (bits R (b 0) 5) (Decode.honest R (b 0)) (Tests.honest R b) s) ↔
    s = shape b (Decode.escape i) := by
  have prim (op : Op) : Decode.primary (Decode.honest R (b 0)) (Decode.code op) = 0 := by
    rw [Decode.primary_honest,h.1,if_neg (Ne.symm (Decode.code_ne_zero _))]
  have sec (j : BitVec 3) : Decode.secondary (Decode.honest R (b 0)) j =
      if i = j then 1 else 0 := by
    rw [Decode.secondary_honest,h.1,h.2]
    simp
  have jci (t : Bool) :
      Tests.read (Tests.honest R b) (.inl 0) - liftBit (!t) = 0 ↔ t = (b 1 != 0) := by
    rw [Tests.read_honest,sub_eq_zero]
    change (if b 1 = 0 then (1:R) else 0) = _ ↔ _
    cases t <;> by_cases e : b 1 = 0 <;> simp [e,liftBit]
  obtain ⟨j⟩ := i
  fin_cases j <;> cases s <;> simp [req,cons,nil,prim,sec,jci,Decode.escape,shape]
  all_goals split <;> simp_all

theorem selected [Field R] (b : Window) (s : Shape) :
    Vanish (req (bits R (b 0) 5) (Decode.honest R (b 0)) (Tests.honest R b) s) ↔
    s = shape b (Instruction.ofByte (b 0)) := by
  obtain ⟨h,eq⟩ := Decode.dispatch (b 0)
  rw [← eq]
  cases e : Decode.route (b 0) with
  | ordinary op => rw [e] at h; exact selected_ordinary b op h s
  | special i => rw [e] at h; exact selected_special b i h s

theorem correct (f : Binary) (b : Window) (w : Columns f.K) :
    Vanish (residuals (Tests.lift f.K b) w) ↔ w = honest f b := by
  obtain ⟨u,t,e⟩ := w
  rw [residuals,vanish_append,vanish_append,Tests.correct f,Tests.lift,Decode.correct]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,h⟩
    obtain rfl := (Shape.correct _ _ (selected b) e).mp h
    rfl
  · intro h
    cases h
    exact ⟨⟨rfl,rfl⟩,(Shape.correct _ _ (selected b) _).mpr rfl⟩

end Uxn.ZK.Proof.Universal.Cpu.Select
