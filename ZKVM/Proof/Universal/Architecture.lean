import ZKVM.Proof.Universal.Relations
import ZKVM.Proof.Executable.Verifier
import ZKVM.Proof.Executable.Prover
import ZKVM.Proof.Realization.Transfer
import ZKVM.Proof.Serial.Bytes
import ZKVM.Proof.Uniform.Advantage

/-! Whole-program STARK component boundaries. Only the prover and the
simulation proof see the private trace. Tests see an authenticated public
transcript. The specification's bit machines are witnesses in Prop. -/
namespace Uxn.ZK.Proof.Universal
open Code Realization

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

def Private := ∀ choose observe : Cost.PPT,
  ∃ e n₀, ∀ n ≥ n₀, ∃ k, Uniform.After choose observe (real (raw f a)) (view a) n (n^e) k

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

theorem secure (algebra : Algebra f a) (privateView : Private f a) (plans : Programs f a) :
    Secure (system f a) := by
  have failure : Executable.Producer.Rejects (raw f a) := by
    intro i bad
    simp only [raw,Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp bad)]
  obtain ⟨p,k,produce⟩ := Executable.Producer.machine (raw f a) (complete f a algebra) failure plans.prove
  obtain ⟨v,d,act⟩ := plans.checkBytes
  obtain ⟨j,accept⟩ := Executable.clocked (accept := check a) (after := fun n x z g => (receive a n x z g).2)
    act plans.succinct (fun n x z g h => Bool.eq_false_iff.mpr fun yes =>
      h ((check_accepts a ..).mp yes).1)
  obtain ⟨draws,same⟩ := produce (max k j) (le_max_left ..)
  have eq : System.ofMachines p v.compile (max k j) = system f a :=
    congrArg₂ System.mk (same v.compile) (accept _ (le_max_right ..) p)
  refine ⟨⟨_,_,_,eq⟩,?_,?_,?_⟩
  · intro n run r g
    exact complete f a algebra n run (r ∘ Executable.Request.position ⟨n,run.input,run.stdin⟩) g
  · rw [← eq]
    apply Protocol.transfer _ _ _ a.tests _ (interactive f a algebra)
    intro n _ x z g _ out yes
    have matchOutput : out = (some [check a n x z g],(receive a n x z g).2) :=
      (act n x z g).only yes
    rw [matchOutput] at yes ⊢
    have accepted : check a n x z g = true := by simpa using yes
    obtain ⟨_,t,_,verified⟩ := (check_accepts a ..).mp accepted
    exact ⟨t,verified⟩
  · rw [← eq]
    obtain ⟨s,l,run⟩ := plans.simulate.sampled
    refine ⟨⟨s.compile,l+1⟩,fun choose observe =>
      aligned_close choose observe ?_ ?_ (Uniform.close _ _ _ _ (privateView choose observe))⟩
    · intro n u
      have h := (draws n u).map (fun m g => ((decode Receipt (m g).1).map bits,(m g).2))
      have id : (fun r g => ((decode Receipt (real (raw f a) n u r g).1).map bits,
          (real (raw f a) n u r g).2)) = real (raw f a) n u := by
        funext r g
        unfold real
        cases (raw f a).prove n u.input u.stdin r g with
        | mk output oracle =>
          cases output
          · rfl
          · simp only [Option.map_some,decode_receipt]
      rw [id] at h
      exact h
    · intro n u
      have ok := run (n,u)
      rw [show Sources.simulate.span (n,u) = 1 from rfl,Nat.one_mul] at ok
      exact (ok.draws (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self l))).map
        fun t g => ((t g).1.map (bits u.output ++ ·),(t g).2)

end Uxn.ZK.Proof.Universal
