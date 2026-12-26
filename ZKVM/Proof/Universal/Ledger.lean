import ZKVM.Proof.Universal.Devices

/-! Chronological composition of the local transition rule. The
inactive suffix contributes neither traffic nor writes and cannot be
followed by resumed execution. -/
namespace Uxn.ZK.Proof.Universal.Controller
open Cpu.PageUnit

structure Event where
  device : Data
  write : Option Host.Write
  request : Option Arguments.Packet

def Audit (x : PublicInput) (exit : UInt32) (s : Status) : List Event → Prop
  | [] => s = none
  | p :: ps => ∃ t, Advances x exit p.device s p.write p.request t ∧ Audit x exit t ps

def writes (ps : List Event) := ps.filterMap Event.write
def packets (ps : List Event) := ps.map (fun p => p.device.events)
def expand (n : Nat) (rs : List Sample) :=
  rs.map Sample.accesses ++ List.replicate (n - rs.length) []

variable {x : PublicInput} {exit : UInt32} {s : Console.State} {eof : Bool}
  {ps : List Event} {xs : List Sample}

theorem inactive (ok : Audit x exit none ps) :
    writes ps = [] ∧ packets ps = List.replicate ps.length [] := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rcases p with ⟨a,w,q⟩
    obtain ⟨t,step,tail⟩ := ok
    cases step with
    | idle h =>
      obtain ⟨no,empty⟩ := ih tail
      change a.mode = .idle at h
      refine ⟨no,?_⟩
      change a.events :: packets ps = _
      rw [empty,List.length_cons,List.replicate_succ,Data.events,h]
      rfl

theorem extract (ok : Audit x exit (some (s,eof)) ps) :
    ∃ rs, Console.Path x.args ps.length s eof rs ⟨writes ps,exit⟩ ∧
      packets ps = expand ps.length rs := by
  induction ps generalizing s eof with
  | nil => cases ok
  | cons p ps ih =>
    rcases p with ⟨a,w,q⟩
    obtain ⟨t,step,tail⟩ := ok
    cases step with
    | stop hit =>
      obtain ⟨no,empty⟩ := inactive tail
      refine ⟨[⟨a.events,none⟩],?_,?_⟩
      · rw [show writes (⟨a,none,_⟩::ps) = writes ps from rfl,no]
        exact .stop hit
      · change a.events :: packets ps = _
        rw [empty]
        simp [expand]
    | move hit =>
      obtain ⟨rs,path,eq⟩ := ih tail
      refine ⟨⟨a.events,none⟩ :: rs,?_,?_⟩
      · have same := Console.Path.move hit path
        cases w <;> exact same
      · change a.events :: packets ps = _
        rw [eq]
        simp [expand]
    | @input _ _ _ token hit sticky =>
      obtain ⟨rs,path,eq⟩ := ih tail
      refine ⟨⟨a.events,token⟩ :: rs,Console.Path.input hit sticky path,?_⟩
      change a.events :: packets ps = _
      rw [eq]
      simp [expand]

def reset (x : PublicInput) : Status := some (Console.initial x,false)

theorem run {y : PublicOutput} (length : ps.length = x.steps) (ok : Audit x y.exitCode (reset x) ps)
    (out : writes ps = y.writes) :
    ∃ rs, Links cpu x.steps (start x) false rs y ∧
      (∀ r ∈ rs, r.accesses.length ≤ 13) ∧ packets ps = expand x.steps rs := by
  obtain ⟨rs,path,pack⟩ := extract ok
  rw [length,out] at path
  exact ⟨rs,(Console.path_iff x).mp path,path.accesses,length ▸ pack⟩

theorem expand_at (n : Nat) (rs : List Sample) (i : Fin n) (j : Fin 16) :
    ((expand n rs)[i.val]?.getD [])[j.val]? =
      rs[i.val]?.bind (fun r => r.accesses[j.val]?) := by
  by_cases lt : i.val < rs.length
  · simp [expand,List.getElem?_append_left (show i.val < (rs.map Sample.accesses).length by simpa),
      List.getElem?_eq_getElem lt]
  · rw [expand,List.getElem?_append_right (by simpa using le_of_not_gt lt),
      List.getElem?_eq_none (le_of_not_gt lt)]
    simp [show i.val - rs.length < n - rs.length by omega]

end Uxn.ZK.Proof.Universal.Controller
