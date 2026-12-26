import ZKVM.Proof.Executable.Fill
import ZKVM.Proof.Executable.Input

/-!
Feed the deterministic prover a long enough prefix of the tape.
The degree determining its length appears only in the machine proof.
No input is assumed to finish, and failure leaves the oracle untouched.
-/
namespace Uxn.ZK.Proof.Executable
open Compiler Compute Uxn.ZK.Proof.Stream Code Drawing

abbrev Trial := Drawing.Trial Request

def supply (d : Nat) (i : Trial) := tape i.2.1 0 (i.1.blocks d).count

def source (d : Nat) : Source Trial where
  toClock := Request.clock.map Prod.fst
  data j := pair (supply d j) j.1.data
  fits := by
    simp only [pair_length,supply,tape_length]
    exact ((((Fits.left (Poly.const 2) (Request.volume d)).add (Fits.const 1)).add
      Request.source.fits).map Prod.fst)

theorem original (d : Nat) : Link Request.source (source d) Prod.fst :=
  ⟨(Stream.Produces.data _).second,Poly.base,Fits.span _⟩

namespace Producer
variable (P : System)

def Rejects := ∀ i : Trial, (Interpreter.execute i.1.x i.1.w).isSome = false →
  P.prove i.1.n i.1.x i.1.w i.2.1 i.2.2 = (none,i.2.2)

def Ready := Scheduled Sources.prove (fun i => real P i.1 i.2)

def result (i : Trial) := P.prove i.1.n i.1.x i.1.w i.2.1 i.2.2
def message (i : Trial) := ((result P i).1.map bits).getD []

theorem successful (complete : Complete P) (n : Nat) (a : Run) (s : Coins) (g : Oracle) :
    (some (message P (⟨n,a.input,a.stdin⟩,s,g)),(result P (⟨n,a.input,a.stdin⟩,s,g)).2) =
      real P n a s g := by
  obtain ⟨z,h,_,_⟩ := complete n a s g
  change (P.prove n a.input a.stdin s g).1 = some z at h
  simp only [message,result,real,h,Option.map_some,Option.getD_some]

theorem filled (complete : Complete P) (failure : Rejects P) (plan : Ready P) : ∃ d, Calls (source d) .readOnly (fun i => i.2.2)
    (message P) (fun i => (result P i).2) := by
  obtain ⟨p,plan,y,h,run,eq⟩ := plan
  obtain ⟨d,bound⟩ := plan.length.degree
  refine ⟨d,?_⟩
  apply Calls.cases (Request.tested.pull (original d))
  · let J := {i : Trial // (Interpreter.execute i.1.x i.1.w).isSome = true}
    let f := fun i : J => i.val
    choose out done using fun i : J => Option.isSome_iff_exists.mp i.property
    let a : J → Run := fun i =>
      ⟨i.val.1.x,i.val.1.w,out i,(Interpreter.execute_iff ..).mp (done i)⟩
    let project : J → Sources.Production := fun i => (i.val.1.n,a i)
    let trial : J → Drawing.Trial Sources.Production := fun i => (project i,i.val.2)
    have base := Link.map (source d) f
    have l : Link Sources.prove ((source d).map f) project :=
      ⟨((original d).trans base).read,Poly.base,Fits.span _⟩
    have bits : Stream.Produces ((source d).map f) (fun i => supply d i.val) :=
      (Stream.Produces.data _).first
    have raw : Written ((source d).map f) (fun i => p (project i)) :=
      Stream.Produces.pull (x := fun i => code (p i)) plan l
    have limit (i : J) : need (p (project i)) ≤ (i.val.1.blocks d).count :=
      (needed _).trans ((bound (project i)).trans (Request.enough _ _))
    have filled := Fill.provided (I := J) raw (r := fun i : J => i.val.2.1)
      (n := fun i : J => (i.val.1.blocks d).count) bits limit
    have sub : Link plan.source ((source d).map f) trial :=
      ⟨filled.pair l.read,Poly.base,Fits.span _⟩
    have agrees (i : J) : (some (y (trial i)),h (trial i)) =
        (some (message P i.val),(result P i.val).2) :=
      (eq (project i) i.val.2.1 i.val.2.2).trans (successful P complete _ (a i) _ _).symm
    exact (run.pull sub).congr (fun i => Option.some.inj (congrArg Prod.fst (agrees i)))
      (fun i => congrArg Prod.snd (agrees i))
  · let J := {i : Trial // (Interpreter.execute i.1.x i.1.w).isSome = false}
    refine (Calls.pure (Stream.Produces.const ((source d).map (fun i : J => i.val)) [])
      .readOnly (fun i => i.val.2.2)).congr ?_ ?_
    · intro i
      rw [message,result,failure i.val i.property]
      rfl
    · intro i
      rw [result,failure i.val i.property]

end Producer

end Uxn.ZK.Proof.Executable
