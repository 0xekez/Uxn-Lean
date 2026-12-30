import ZKVM.ZK

/-! The execution relation shared by proof systems for the closed host. -/
namespace Uxn.ZK.Proof.Universal

structure Front (W : Type) where
  trace : PublicInput → Stdin → W
  valid : PublicInput → PublicOutput → W → Prop
  honest : ∀ a : Run, valid a.input a.output (trace a.input a.stdin)
  extract : ∀ x y t, valid x y t → ∃ w, Executes x w y

/-- Valid traces and finishing executions describe exactly the same
public statements, independently of the protocol used to prove them. -/
theorem Front.realizable (f : Front W) (x : PublicInput) (y : PublicOutput) :
    (∃ w, Executes x w y) ↔ ∃ t, f.valid x y t :=
  ⟨fun ⟨w,h⟩ => ⟨_,f.honest ⟨x,w,y,h⟩⟩,fun ⟨t,h⟩ => f.extract x y t h⟩

end Uxn.ZK.Proof.Universal
