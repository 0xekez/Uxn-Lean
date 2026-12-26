import ZKVM.Proof.Universal.Cpu.PageData

/-! A controller stream needs just 227 bits per page. The thirteen
old bytes and incoming registers determine the entire bus transaction.
All instruction modes use the same record width. -/
namespace Uxn.ZK.Proof.Universal.Cpu.PageUnit
variable {n : Nat}

def chunk (x : BitVec n) (rest : List Bool) : List Bool :=
  List.ofFn (fun i : Fin n => x.getLsbD i.val) ++ rest

theorem chunk_length (x : BitVec n) (rest : List Bool) : (chunk x rest).length = n+rest.length := by
  simp [chunk]

theorem chunk_eq {x y : BitVec n} {a b : List Bool} :
    chunk x a = chunk y b ↔ x = y ∧ a = b := by
  constructor
  · intro h
    obtain ⟨e,r⟩ := List.append_inj h (by simp)
    rw [List.ofFn_inj] at e
    exact ⟨BitVec.eq_of_getLsbD_eq (fun i hi => congrFun e ⟨i,hi⟩),r⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def modeBits : SlotRouter.Mode → BitVec 2
  | .idle => 0
  | .eval => 1
  | .deliver => 2
  | .poll => 3

theorem modeBits_injective : Function.Injective modeBits := by
  intro x y
  cases x <;> cases y <;> decide

def regBits (r : Regs) (rest : List Bool) : List Bool :=
  chunk r.pc <| chunk r.wsp <| chunk r.rsp <| chunk r.vector <|
    r.name.isSome :: chunk (r.name.getD 0) (chunk r.length rest)

theorem regBits_eq {x y : Regs} {a b : List Bool} :
    regBits x a = regBits y b ↔ x = y ∧ a = b := by
  obtain ⟨_,_,_,_,(_|_),_⟩ := x
  all_goals obtain ⟨_,_,_,_,(_|_),_⟩ := y
  all_goals simp [regBits,chunk_eq,and_assoc]

def oldBits (b : Window) (rest : List Bool) : Nat → List Bool
  | 0 => rest
  | i+1 => chunk (b i) (oldBits b rest i)

theorem oldBits_length (b : Window) (rest : List Bool) (n : Nat) :
    (oldBits b rest n).length = 8*n+rest.length := by
  induction n with
  | zero => simp [oldBits]
  | succ n ih => rw [oldBits,chunk_length,ih]; omega

theorem oldBits_eq {x y : Window} {a b : List Bool} {n : Nat}
    (e : oldBits x a n = oldBits y b n) : (∀ i < n, x i = y i) ∧ a = b := by
  induction n with
  | zero => exact ⟨fun _ h => False.elim (by omega),e⟩
  | succ n ih =>
    rw [oldBits,oldBits,chunk_eq] at e
    obtain ⟨small,eq⟩ := ih e.2
    refine ⟨fun i hi => ?_,eq⟩
    by_cases z : i = n
    · exact z.symm ▸ e.1
    · exact small i (by omega)

def key (x : Data) : List Bool :=
  regBits x.regs <| oldBits (window x.accesses)
    (chunk (modeBits x.mode) <| chunk x.value <| chunk x.kind <| chunk x.oldRead <|
      chunk x.oldType <| chunk x.status []) 13

theorem key_length (x : Data) : (key x).length = 227 := by
  simp [key,regBits,chunk_length,oldBits_length]

private theorem same_transaction {r s : Regs} {xs ys : List Access} {t u : Retire}
    (h : Bus.Matches (cpu r) xs t) (g : Bus.Matches (cpu s) ys u)
    (eq : r = s) (e : ∀ i < 13, window xs i = window ys i) : xs = ys ∧ t = u := by
  have hx := (Body.matches_bounds _ _ _ h).1
  have hy := (Body.matches_bounds _ _ _ g).1
  have win : window xs = window ys := by
    funext i
    by_cases hi : i < 13
    · exact e i hi
    · rw [window,window,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  rw [transaction_iff,win,eq] at h
  rw [transaction_iff] at g
  exact Prod.mk.inj (h.symm.trans g)

theorem key_injective {x y : Data} (hx : x.Valid) (hy : y.Valid) (e : key x = key y) : x = y := by
  rw [key,key,regBits_eq] at e
  obtain ⟨hw,hs⟩ := oldBits_eq e.2
  have t := same_transaction hx hy e.1 hw
  simp only [chunk_eq,modeBits_injective.eq_iff] at hs
  cases x; cases y
  exact Data.mk.injEq .. |>.mpr ⟨e.1,t.1,t.2,hs.1,hs.2.1,hs.2.2.1,
    hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1⟩

end Uxn.ZK.Proof.Universal.Cpu.PageUnit
