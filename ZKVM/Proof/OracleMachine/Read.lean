import ZKVM.Proof.Folding.Neighbours
import ZKVM.Proof.Hiding.High

/-!
A pass with a specified initial and final oracle. The index can
name an oracle but the program can inspect it only by making
queries. Work stack suffixes and the input suffix are preserved.
-/
namespace Uxn.ZK.Proof.Stream
open Compiler Compute
variable {I J : Type}

def Calls (e : Source I) (mode : Cost.Access) (g : I → Oracle)
    (x : I → Bits) (h : I → Oracle) :=
  ∃ p : Routine Unit, ∃ t, Fits e.toClock t ∧
    ∀ i, Sends (.oracle mode) p (e.data i) (g i) (t i) (x i) (h i)

namespace Calls
variable {e : Source I} {a : Source J} {mode : Cost.Access}
  {g h k : I → Oracle} {x y : I → Bits}

theorem pure (h : Produces e x) (mode : Cost.Access) (g : I → Oracle) :
    Calls e mode g x g := by
  obtain ⟨p,t,cost,act⟩ := h
  exact ⟨p,t,cost,fun i => Sends.pure _ _ (act i)⟩

theorem fits (h : Calls e mode g x k) : Fits e.toClock (fun i => (x i).length) := by
  obtain ⟨p,t,cost,act⟩ := h
  refine (e.fits.add cost).mono ?_
  intro i
  have le := Block.Walk.growth (act i [] [] (fun _ => false))
  simp only [Port.oracle,Store.place_id,List.append_nil,frame_length] at le
  omega

theorem pull {f : J → I} (c : Calls e mode g x h) (l : Link e a f) :
    Calls a mode (fun j => g (f j)) (fun j => x (f j)) (fun j => h (f j)) := by
  obtain ⟨p,t,clock,run⟩ := pure l.read mode (fun j => g (f j))
  obtain ⟨q,u,bound,work⟩ := c
  exact ⟨p.seq q,_,clock.add (bound.comp f l.scale l.span),
    fun j => (run j).seq (work (f j))⟩

theorem congr (c : Calls e mode g x h) (eq : ∀ i, x i = y i) (same : ∀ i, h i = k i) :
    Calls e mode g y k := by
  rw [← funext eq,← funext same]
  exact c

theorem seq (c : Calls e mode g x h) (d : Calls ⟨e.toClock,x,c.fits⟩ mode h y k) :
    Calls e mode g y k := by
  obtain ⟨q,u,bound,work⟩ := d
  obtain ⟨p,t,clock,run⟩ := c
  exact ⟨p.seq q,_,clock.add bound,fun i => (run i).seq (work i)⟩

theorem thenDo (c : Calls e mode g x h) (d : Produces ⟨e.toClock,x,c.fits⟩ y) :
    Calls e mode g y h := c.seq (pure d mode h)

end Calls
end Uxn.ZK.Proof.Stream
