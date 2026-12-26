import ZKVM.Proof.Openings.Archive

/-! Assemble packets in request order, including repeated requests. -/
namespace Uxn.ZK.Proof.Openings
open Compute Uxn.ZK.Proof.Stream Protocol Proximity

def packets (ls : List Layer) (xs : List Address) :=
  (xs.filterMap (Address.pick ls)).map fun p => Serial.packet.put p.packet

def Outputs {I : Type} (e : Source I) (mode : Cost.Access) (g : I → Oracle)
    (ls : I → List Layer) (xs : I → List Address) :=
  Calls e mode g (fun i => series (packets (ls i) (xs i))) g

namespace Outputs
variable {I : Type} {e : Source I} {mode : Cost.Access} {g : I → Oracle}
  {ls : I → List Layer} {xs ys : I → List Address} {k : I → Nat}

theorem congr (a : Outputs e mode g ls xs) (eq : ∀ i, xs i = ys i) : Outputs e mode g ls ys :=
  (funext eq : xs = ys) ▸ a

theorem append (a : Outputs e mode g ls xs) (b : Outputs e mode g ls ys) :
    Outputs e mode g ls (fun i => xs i ++ ys i) := by
  unfold Outputs at *
  exact (a.concat b).congr (fun _ => by simp [packets]) (fun _ => rfl)

private theorem flatten {k : Nat} (ls : List Layer) (v : Fin k → List Address) :
    (List.finRange k).flatMap (fun j => packets ls (v j)) =
      packets ls ((List.finRange k).flatMap v) := by
  generalize List.finRange k = js
  induction js with
  | nil => rfl
  | cons a js ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih]
    simp [packets]

theorem groups (num : Counter e k) (v : (i : I) → Fin (k i) → List Address)
    (each : ∀ {J : Type} {a : Source J} (f : J → I) (j : (x : J) → Fin (k (f x))),
      Link e a f → Counter a (fun x => (j x).val) →
      Outputs a mode (fun x => g (f x)) (fun x => ls (f x)) (fun x => v (f x) (j x))) :
    Outputs e mode g ls (fun i => (List.finRange (k i)).flatMap (v i)) := by
  have all := Calls.groups (mode := mode) (g := g) num
    (fun i j => packets (ls i) (v i j)) each
  exact all.congr (fun _ => congrArg series (flatten ..)) (fun _ => rfl)

end Outputs
end Uxn.ZK.Proof.Openings
