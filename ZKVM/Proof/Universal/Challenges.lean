import ZKVM.Proof.Universal.WireLaw

/-! Ordered soundness. The first challenge tests the base assignment,
the second tests its extension, and the third interleaves the entire
committed matrix for scalar FRI. At each stage the exceptional set is
fixed before the first reply bit is read. -/
namespace Uxn.ZK.Proof.Universal.Circuit
open Geometry Protocol Proximity

variable {n c h k l s : Nat} (v : Circuit n c h k l s)

def Implication (goal : Prop) (base : Mat (Fin k) (Row h) (Scalar c h)) (a : Scalar c h) :=
  ∀ aux : Mat (Fin l) (Row h) (Scalar c h), (v.gates a).Valid (Fin.append base aux) → goal

def Binding (goal : Prop) :=
  ∀ base, ∃ bad : Finset (Scalar c h), bad.card ≤ 2^(2*n+scalarExtra n c h) ∧
    ∀ a ∉ bad, v.Implication goal base a

noncomputable def assignment (m : Nat) (xs : Protocol.Rows) :=
  (grid c v.slots).extract (readMatrix c h m xs)

noncomputable def combined (base aux : Protocol.Rows) :=
  Fin.append (v.assignment k base) (v.assignment l aux)

theorem original (base aux proof : Protocol.Rows) :
    (grid c v.slots).extract (fun j => matrix c h k l s base aux proof (.inl j)) =
      v.combined base aux := by
  funext j i
  cases j using Fin.addCases <;>
    simp only [combined,Fin.append_left,Fin.append_right] <;>
    unfold assignment Domain.extract <;> congr 2 <;> funext t <;>
    simp only [matrix,full,join,readMatrix,Fin.append_left,Fin.append_right]

def Stage (goal : Prop) (older : Fri.Entries) (rows : Protocol.Rows) (d : Bits) : Prop :=
  let f := FieldAt c h
  match older with
  | [] => v.Implication goal (v.assignment k rows) (f.read d)
  | [base] =>
    let g := v.gates (f.read base.message.reply)
    let t := v.combined base.rows rows
    g.Combined t (f.read d) → g.Valid t
  | [aux,base] =>
    Interleave.Safe (grid c v.slots).code (4 * Fintype.card (Row h)) (mask c h s rows)
      (matrix c h k l s base.rows aux.rows rows) (weight f d)
  | _ => True

def extra (_v : Circuit n c h k l s) (older : Fri.Entries) :=
  if older.length = 2 then mixExtra n c h (k+l) s else scalarExtra n c h

def Safe (goal : Prop) : Fri.Entries → Prop
  | [] => True
  | e :: older => Safe goal older ∧
      (e.message.commit.extra = v.extra older → v.Stage goal older e.rows e.message.reply)

include v in
theorem scalar (P : Scalar c h → Prop) (bad : Finset (Scalar c h))
    (small : bad.card ≤ 2^(2*n+scalarExtra n c h)) (ok : ∀ a ∉ bad, P a) :
    ∃ lost : List Bits, lost.length ≤ 2^(2*n+scalarExtra n c h) ∧
      ∀ d : Bits, d.length = n+(2*n+scalarExtra n c h) → d ∉ lost → P ((FieldAt c h).read d) := by
  let f := FieldAt c h
  have inj : InjectsAt (n+(2*n+scalarExtra n c h)) f.read :=
    fun _ _ hx hy eq => f.read_injective v.width.le hx hy eq
  obtain ⟨lost,bound,hit⟩ := pullback inj bad
  exact ⟨lost,bound.trans small,fun d len out => ok _ (fun mem => out (hit d len mem))⟩

variable {goal : Prop}

theorem few (bind : v.Binding goal) (older : Fri.Entries) (rows : Protocol.Rows) :
    ∃ bad : List Bits, bad.length ≤ 2^(2*n+v.extra older) ∧
      ∀ d : Bits, d.length = n+(2*n+v.extra older) → d ∉ bad → v.Stage goal older rows d := by
  match older with
  | [] =>
    obtain ⟨bad,small,ok⟩ := bind (v.assignment k rows)
    exact v.scalar _ bad small ok
  | [base] =>
    let g := v.gates ((FieldAt c h).read base.message.reply)
    let t := v.combined base.rows rows
    obtain ⟨bad,small,ok⟩ := g.exceptions t
    exact v.scalar (fun z => g.Combined t z → g.Valid t) bad (small.trans (v.size _)) ok
  | [aux,base] =>
    exact weight_replies v.slots (mask c h s rows) (matrix c h k l s base.rows aux.rows rows) v.mix
  | _ :: _ :: _ :: _ => exact ⟨[],Nat.zero_le _,fun _ _ _ => trivial⟩

def prior (bind : v.Binding goal) : Protocol.Rule n where
  safe := v.Safe goal
  init := trivial
  step older msg rows := by
    by_cases right : msg.extra = v.extra older
    · obtain ⟨bad,small,ok⟩ := v.few bind older rows
      refine ⟨bad,by rw [right]; exact small,?_⟩
      intro d len safe clean
      rw [Commit.width,right] at len
      exact ⟨safe,fun _ => ok d len clean⟩
    · exact ⟨[],Nat.zero_le _,fun _ _ safe _ => ⟨safe,fun eq => (right eq).elim⟩⟩

end Uxn.ZK.Proof.Universal.Circuit
