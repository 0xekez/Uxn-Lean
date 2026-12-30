import ZKVM.Proof.Universal.Front
import ZKVM.Proof.Universal.Relations
import ZKVM.Proof.Executable.Verifier
import ZKVM.Proof.Executable.Prover
import ZKVM.Proof.Realization.Transfer

/-! Whole-program STARK component boundaries. Only the prover and the
simulation proof see the private trace. Tests see an authenticated public
transcript. The specification's bit machines are witnesses in Prop. -/
namespace Uxn.ZK.Proof.Universal
open Code Realization

structure Argument (W : Type) where
  send : Nat → PublicInput → PublicOutput → W → Coins → RO.Read Protocol.Transcript
  tests : Protocol.Tests
  simulate : Nat → PublicInput → PublicOutput → Coins → RO.Read (Option Bits)
  limit : Size.Quantity

variable {W : Type} (f : Front W) (a : Argument W)

def receive (n : Nat) (x : PublicInput) (z : Receipt) : RO.Read Bool :=
  match Serial.decode (Protocol.statement (x,z.output)) z.proofBytes with
  | none => pure false
  | some t => Protocol.verify n (a.tests n x z.output) t

def check (n : Nat) (x : PublicInput) (z : Receipt) (g : Oracle) :=
  (receive a n x z g).1 && decide (z.proofBytes.size ≤ a.limit n x z.output)

/-- An accepted receipt fits the size limit and decodes to a transcript
whose verification leaves the same oracle history as the byte verifier. -/
theorem check_accepts (n : Nat) (x : PublicInput) (z : Receipt) (g : Oracle) :
    check a n x z g = true ↔ z.proofBytes.size ≤ a.limit n x z.output ∧
      ∃ t, Serial.decode (Protocol.statement (x,z.output)) z.proofBytes = some t ∧
        Protocol.verify n (a.tests n x z.output) t g = (true,(receive a n x z g).2) := by
  simp only [check,receive,Bool.and_eq_true,decide_eq_true_eq]
  cases Serial.decode (Protocol.statement (x,z.output)) z.proofBytes with
  | none => simp [pure,StateT.pure]
  | some t =>
    constructor
    · exact fun ⟨ok,cap⟩ => ⟨cap,t,rfl,Prod.ext ok rfl⟩
    · rintro ⟨cap,q,eq,verified⟩
      cases eq
      exact ⟨congrArg Prod.fst verified,cap⟩

def raw : System where
  prove n x w r g :=
    match Interpreter.execute x w with
    | none => (none,g)
    | some y =>
      let p := a.send n x y (f.trace x w) r g
      (some (Whole.receipt x (y,p.1)),p.2)
  verify := check a

def system : System := ⟨Executable.Producer.prove (raw f a),check a⟩

def view : Producer := fun n run r g =>
  let out := a.simulate n run.input run.output r g
  (out.1.map (bits run.output ++ ·),out.2)

/-- The rule is global in the public statement. The forger may choose
the statement adaptively after asking questions of the oracle. -/
structure Algebra : Prop where
  honest : ∀ n x y t r g, f.valid x y t →
    let p := a.send n x y t r g
    (Protocol.verify n (a.tests n x y) p.1 p.2).1 = true ∧
    (Serial.encode (Protocol.statement (x,y)) p.1).size ≤ a.limit n x y
  extract : ∀ n, 0 < n → ∃ rule : Protocol.Rule n, ∀ x y,
    (¬ ∃ t, f.valid x y t) → Protocol.Rejects rule (a.tests n x y)

/-- Plans describe the three streaming programs, including all verifier
reads on untrusted receipts. Their clock degrees are inferred later. -/
structure Programs : Prop where
  prove : Executable.Producer.Ready (raw f a)
  simulate : Drawing.Scheduled Sources.simulate
    (fun i => a.simulate i.1 i.2.input i.2.output) .simulation
  checkBytes : ∃ p d, ∀ n x z g, Compiler.Returns p .readOnly (bits (n,x,z))
    (fun _ => false) g (Compiler.verifierTime d n x z)
      (some [check a n x z g],(receive a n x z g).2)
  succinct : Size.Poly a.limit

theorem interactive (h : Algebra f a) (n : Nat) (pos : 0 < n) :
    Protocol.Interactive a.tests n := by
  obtain ⟨rule,ok⟩ := h.extract n pos
  exact ⟨rule,fun x y bad => ok x y ((f.realizable x y).not.mp bad)⟩

theorem complete (h : Algebra f a) : Complete (raw f a) := by
  intro n run r g
  obtain ⟨ok,cap⟩ := h.honest n _ _ _ r g (f.honest run)
  simp only [raw,(Interpreter.execute_iff ..).mpr run.finished,Option.some.injEq]
  refine ⟨_,rfl,rfl,(check_accepts a ..).mpr ⟨cap,_,Serial.decode_encode ..,?_⟩⟩
  simp only [receive,Whole.receipt,Serial.decode_encode]
  exact Prod.ext ok rfl

end Uxn.ZK.Proof.Universal
