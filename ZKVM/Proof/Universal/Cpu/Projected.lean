import ZKVM.Proof.Universal.Cpu.RouteValues

namespace Uxn.ZK.Proof.Universal.Cpu
open Air Proximity Plan

variable {R S : Type}

def orient [CommRing R] (s : R) (t : Retirement R) : Retirement R :=
  {t with state.wsp := Stack.mux s t.state.wsp t.state.rsp,
          state.rsp := Stack.mux s t.state.rsp t.state.wsp}

theorem orient_false [CommRing R] (t : Retirement R) : orient 0 t = t := by
  obtain ⟨⟨a,b,c,d,e,f,g⟩,h,i,j,k⟩ := t
  simp [orient,funext_iff,Stack.mux]

theorem orient_true [CommRing R] (t : Retirement R) :
    orient 1 t = {t with state.wsp := t.state.rsp,state.rsp := t.state.wsp} := by
  simp [orient,funext_iff,Stack.mux]

theorem orient_injective [CommRing R] (s : Bool) :
    Function.Injective (orient (R := R) (liftBit s)) := by
  have h (t : Retirement R) : orient (liftBit s) (orient (liftBit s) t) = t := by
    cases s <;> simp [liftBit,orient_true,orient_false]
  exact Function.LeftInverse.injective h

namespace Wires

def events [CommRing R] (q : Wires R) (p : Plan) : List Call → Nat → List (Slot R)
  | [],_ => []
  | .read a :: cs,i => ⟨1,q.address p a,q.b i,q.b i⟩ :: q.events p cs (i+1)
  | .write a x :: cs,i => ⟨1,q.address p a,q.b i,q.byte x⟩ :: q.events p cs (i+1)

def fetch [CommRing R] (q : Wires R) : Slot R := ⟨1,Lanes.ram q.r.pc,q.b 0,q.b 0⟩

def slots [CommRing R] (q : Wires R) (p : Plan) (i : Fin 13) : Slot R :=
  ((q.fetch :: q.events p p.calls 1)[i.val]?).getD (Slot.encode R none)

def state [CommRing R] (q : Wires R) (p : Plan) : Registers R :=
  ⟨q.word p.pc,Stack.push q.aux.stack p.pops (if p.cross then 0 else p.pushes),
    Stack.opposite q.r q.aux.stack (if p.cross then p.pushes else 0),q.word p.vector,
    if p.setName then 1 else q.r.named,if p.setName then q.word p.name else q.r.name,
    q.word p.length⟩

def after [CommRing R] (q : Wires R) (p : Plan) : Retirement R :=
  match p.out with
  | .none => ⟨q.state p,liftBit p.brk,0,0,fun _ => 0⟩
  | .stdout x => ⟨q.state p,liftBit p.brk,1,0,q.byte x⟩
  | .stderr x => ⟨q.state p,liftBit p.brk,0,1,q.byte x⟩

variable (f : Binary) (r : Regs) (b : Window)

theorem events_honest (xs : List Call) (i : Nat) (h : xs.all (Call.legal (tag b).division)) :
    (honest f r b).events (chosen b) xs i =
      ((inputs r b).calls (chosen b) xs i).map (fun a => Slot.encode f.K (some a)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    cases a with
    | read x =>
      rw [events,Input.calls,List.map_cons,addr_honest _ _ _ _ h.1,ih _ h.2]
      rfl
    | write x y =>
      have e := Bool.and_eq_true_iff.mp h.1
      rw [events,Input.calls,List.map_cons,addr_honest _ _ _ _ e.1,byte_honest _ _ _ _ e.2,ih _ h.2]
      rfl

theorem slots_honest (i : Fin 13) :
    (honest f r b).slots (chosen b) i =
      Slot.encode f.K ((inputs r b).transaction (chosen b)).1[i.val]? := by
  let v := inputs r b
  have h := (Plan.legal (tag b)).2.2.1
  have hf : (honest f r b).fetch = Slot.encode f.K (some ⟨.ram r.pc,b 0,b 0⟩) := by
    change Slot.mk _ (Lanes.ram (bits f.K r.pc)) _ _ = _
    rw [Lanes.ram_bits]
    rfl
  have e : (honest f r b).fetch :: (honest f r b).events (chosen b) (chosen b).calls 1 =
      (v.transaction (chosen b)).1.map (fun a => Slot.encode f.K (some a)) := by
    rw [hf,events_honest f r b (chosen b).calls 1 h]
    rfl
  rw [slots,e,List.getElem?_map]
  change _ = Slot.encode f.K (v.transaction (chosen b)).1[i.val]?
  cases (v.transaction (chosen b)).1[i.val]? <;> rfl

private theorem state_honest :
    let v := inputs r b
    let p := chosen b
    let t := Registers.encode f.K (v.state p)
    (honest f r b).state p =
    { t with wsp := bits f.K (Input.plus (v.base p) (if p.cross then 0 else p.pushes)),
             rsp := bits f.K (Input.plus v.other (if p.cross then p.pushes else 0)) } := by
  obtain ⟨_,_,_,pc,vec,name,len,_⟩ := Plan.legal (tag b)
  let v := inputs r b
  have st : (honest f r b).aux.stack = Stack.honest f v := rfl
  have init : (honest f r b).r = Registers.encode f.K v.r := rfl
  dsimp only
  rw [state,word_honest f r b (chosen b).pc pc,word_honest f r b (chosen b).vector vec,
    word_honest f r b (chosen b).name name,word_honest f r b (chosen b).length len,st,init,Stack.push_honest,Stack.opposite_honest]
  simp only [Registers.encode,Input.state]
  cases (chosen b).setName <;> rfl

theorem after_honest :
    (honest f r b).after (chosen b) =
      orient (liftBit (inputs r b).ret) (Retirement.encode f.K ((inputs r b).retire (chosen b))) := by
  have h : (chosen b).out.legal (tag b).division = true := (Plan.legal (tag b)).2.2.2.2.2.2.2
  have st := state_honest f r b
  dsimp only at st
  simp only [after,Input.retire]
  cases e : (chosen b).out <;> rw [e] at h <;> simp only [Print.legal] at h
  all_goals
    rw [st]
    simp only [Retirement.encode,Registers.encode,Input.state]
    try rw [byte_honest f r b _ h]
    cases (inputs r b).ret <;> simp only [liftBit,Bool.false_eq_true,if_false,if_true,orient_false,
      orient_true]

end Wires
end Uxn.ZK.Proof.Universal.Cpu
