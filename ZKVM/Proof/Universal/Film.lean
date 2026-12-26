import ZKVM.Proof.Universal.Progress

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

/-- The local records have a single chronological successor. Missing
records at the tail are encoded by the absorbing stopped state. -/
abbrev Frame := Option Console.Tick

def before : Frame → Status
  | none => none
  | some t => some (t.prior,t.eof)

def following : Frame → Status
  | none => none
  | some t => after t.eof t.sample.token t.result

def device : Frame → Data
  | none => Data.dummy
  | some t => make t.prior t.sample.accesses

def Good (x : PublicInput) (exit : UInt32) (n : Nat) : Frame → Prop
  | none => True
  | some t => current x n (some (t.prior,t.eof)) ∧
      Bus.Matches (Console.action x.args t.prior) t.sample.accesses t.result ∧
      Permitted exit t.eof t.sample.token t.result

def Film (x : PublicInput) (rs : List Sample) :=
  Console.ticks x.args (Console.initial x) false rs

variable {x : PublicInput} {s : Console.State} {eof : Bool} {rs : List Sample}
  {n t : Nat} {y : PublicOutput}

theorem transitions (path : Console.Path x.args n s eof rs y)
    (cur : current x t (some (s,eof))) :
    let ts := Console.ticks x.args s eof rs
    before ts[0]? = some (s,eof) ∧
    ∀ i, Good x y.exitCode (t+i) ts[i]? ∧ following ts[i]? = before ts[i+1]? := by
  induction path generalizing t with
  | stop hit =>
    simp only [Console.ticks,hit.supply_eq]
    refine ⟨rfl,?_⟩
    rintro (_|i)
    · exact ⟨⟨cur,hit,rfl⟩,rfl⟩
    · simp [Good,following,before]
  | move hit _ ih =>
    obtain ⟨past,aligned⟩ := cur
    obtain ⟨head,tail⟩ := ih (t := t+1) ⟨_,Console.Aligned.move aligned hit⟩
    simp only [Console.ticks,hit.supply_eq]
    refine ⟨rfl,?_⟩
    rintro (_|i)
    · exact ⟨⟨⟨past,aligned⟩,hit,trivial⟩,head.symm⟩
    · rw [show t+i.succ=t+1+i by omega]
      exact tail i
  | @input _ _ _ _ token _ _ _ hit sticky _ ih =>
    obtain ⟨head,tail⟩ := ih (t := t+1) ⟨[],by cases token <;> trivial⟩
    simp only [Console.ticks,hit.supply_eq]
    refine ⟨rfl,?_⟩
    rintro (_|i)
    · exact ⟨⟨cur,hit,sticky⟩,head.symm⟩
    · rw [show t+i.succ=t+1+i by omega]
      exact tail i

namespace Film
variable (path : Console.Path x.args x.steps (Console.initial x) false rs y)
include path

theorem starts : before (Film x rs)[0]? = reset x :=
  (transitions (x := x) (t := 0) path ⟨[],rfl⟩).1

theorem step (i : Nat) :
    Good x y.exitCode i (Film x rs)[i]? ∧
    following (Film x rs)[i]? = before (Film x rs)[i+1]? := by
  simpa only [Nat.zero_add,Film] using (transitions (x := x) (t := 0) path ⟨[],rfl⟩).2 i

theorem bound : (Film x rs).length ≤ x.steps := by
  rw [Film,path.length]
  exact ((Console.path_iff x).mp path).bounded

theorem stopped : before (Film x rs)[x.steps]? = none := by
  rw [List.getElem?_eq_none (bound path)]; rfl

theorem valid (i : Nat) : (device (Film x rs)[i]?).Valid := by
  have h := (step path i).1
  cases eq : (Film x rs)[i]? with
  | none => exact Data.dummy_valid
  | some t =>
    rw [eq] at h
    exact (prepared h.2.1).1

theorem traffic (i : Nat) (j : Fin 16) :
    (device (Film x rs)[i]?).events[j.val]? =
      rs[i]?.bind (fun u => u.accesses[j.val]?) := by
  have h := (step path i).1
  have same : rs[i]? = (Film x rs)[i]?.map Console.Tick.sample := by
    rw [← List.getElem?_map,Film,path.samples]
  rw [same]
  cases eq : (Film x rs)[i]? with
  | none => simp [device,Data.dummy_events]
  | some t =>
    rw [eq] at h
    rw [device,(prepared h.2.1).2.2.1]
    rfl
end Film

end Uxn.ZK.Proof.Universal.Controller
