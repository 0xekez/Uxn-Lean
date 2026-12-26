import ZKVM.Proof.Universal.Cpu.Signals

namespace Uxn.ZK.Proof.Universal.Cpu.SlotRouter
open Cpu.Air Polynomial
variable {R S : Type} {d : Nat}

def events (m : Mode) (xs : List Access) (v k a b t : Byte) : List Access :=
  match m with
  | .eval => xs
  | .deliver =>
    [⟨.port Host.Port.Console.read,a,v⟩,⟨.port Host.Port.Console.type,b,k⟩]
  | .poll => [⟨.port Host.Port.System.state,t,t⟩]
  | .idle => []

def select [Zero R] [One R] (src : Fin 13 → Slot R) (i : Fin 16) : Slot R :=
  if h : i.val < 13 then src ⟨i.val,h⟩ else Slot.encode R none

theorem select_slots [Zero R] [One R] {xs : List Access} {src : Fin 13 → Slot R}
    (size : xs.length ≤ 13) (h : ∀ i, src i = Slot.encode R xs[i.val]?) (i : Fin 16) :
    select src i = Slot.encode R xs[i.val]? := by
  unfold select
  split
  · exact h _
  · rw [List.getElem?_eq_none (by omega)]

def addr [Zero R] (s : R) (port : Byte) : Lane R 17 := fun i =>
  if (BitVec.ofNat 17 (Loc.port port).code).getLsbD i.val then s else 0

def first [CommRing R] (s : Signals R) : Slot R :=
  ⟨s.delivering + s.polling,
    fun i => addr s.delivering Host.Port.Console.read i + addr s.polling Host.Port.System.state i,
    fun i => s.oldRead i + s.status i,fun i => s.value i + s.status i⟩

def second [CommRing R] (s : Signals R) : Slot R :=
  ⟨s.delivering,addr s.delivering Host.Port.Console.type,s.oldType,s.kind⟩

def combine [CommRing R] (s : Signals R) (u : Lane R 34) (lo hi : R) : Lane R 34 :=
  let a := Slot.layout.symm (first s)
  let b := Slot.layout.symm (second s)
  fun i => s.evaluating * u i + lo * a i + hi * b i

def route [CommRing R] (s : Signals R) (u : Lane R 34) (i : Fin 16) : Slot R :=
  Slot.layout (combine s u (if i = 0 then 1 else 0) (if i = 1 then 1 else 0))

theorem blank [Zero R] [One R] :
    Slot.layout.symm (Slot.encode R none) = fun _ => 0 := by
  apply Slot.layout.symm_apply_eq.mpr
  rfl

private theorem addr_zero [Zero R] (p : Byte) : addr (0 : R) p = fun _ => 0 := by
  funext i
  simp [addr]

private theorem addr_one [Zero R] [One R] (p : Byte) :
    addr (1 : R) p = bits R (BitVec.ofNat 17 (Loc.port p).code) := rfl

private theorem first_encoded [CommRing R] (m : Mode) (v k a b t : Byte) :
    first (Signals.encode R m v k a b t) =
    Slot.encode R (events m [] v k a b t)[0]? := by
  cases m <;> simp [first,Signals.encode,Signals.payload,liftBit,events,addr_zero,addr_one,Slot.encode]

private theorem second_encoded [CommRing R] (m : Mode) (v k a b t : Byte) :
    second (Signals.encode R m v k a b t) =
    Slot.encode R (events m [] v k a b t)[1]? := by
  cases m <;> simp [second,Signals.encode,Signals.payload,liftBit,events,addr_zero,addr_one,Slot.encode]

theorem route_typed [CommRing R] (m : Mode) (xs : List Access) (v k a b t : Byte) (i : Fin 16) :
    route (Signals.encode R m v k a b t) (Slot.layout.symm (Slot.encode R xs[i.val]?)) i =
    Slot.encode R (events m xs v k a b t)[i.val]? := by
  rw [route,combine,first_encoded,second_encoded,← Equiv.eq_symm_apply]
  cases m with
  | eval =>
    simp [Signals.encode,liftBit,events,blank]
  | idle =>
    simp [Signals.encode,liftBit,events,blank]
  | deliver | poll =>
    by_cases h : i = 0
    · subst i
      simp [Signals.encode,liftBit,events]
    by_cases g : i = 1
    · subst i
      simp [Signals.encode,liftBit,events]
    have hi : 2 ≤ i.val := by omega
    simp only [h,g,if_false,zero_mul,add_zero]
    have hi' : 1 ≤ i.val := by omega
    simp [Signals.encode,liftBit,events,List.getElem?_eq_none,hi,hi',blank]

end Uxn.ZK.Proof.Universal.Cpu.SlotRouter
