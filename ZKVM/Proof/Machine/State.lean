import ZKVM.Proof.Global.Step
import ZKVM.Proof.Machine.Frame

/-! After public argument processing, the only console continuations
are stdin and done. Encode the exact subtype of residual host states.
EOF and the 32-bit exit status remain explicit. -/
namespace Uxn.ZK.Proof.Logic
open Interpreter

inductive Phase where
  | evaluating (done : Bool)
  | delivering (value kind : Byte) (done : Bool)
  | console (done : Bool)

namespace Phase

def work (done : Bool) : Host.Console := if done then .done else .input

def control : Phase → Host.Control
  | .evaluating done => .evaluating (.console (work done))
  | .delivering v k done => .delivering v k (work done)
  | .console done => .console (work done)

def done : Host.Console → Bool
  | .done => true
  | _ => false

def decode : Host.Control → Phase
  | .evaluating (.console w) => .evaluating (done w)
  | .delivering v k w => .delivering v k (done w)
  | .console w => .console (done w)
  | .evaluating (.arguments _) => .console true

theorem valid (p : Phase) : AfterArgs p.control := by
  have ok (b : Bool) : NoArgs (work b) := by cases b <;> exact True.intro
  cases p <;> exact ok _

theorem roundtrip (p : Phase) : decode p.control = p := by
  have eq (b : Bool) : done (work b) = b := by cases b <;> rfl
  cases p <;> simp [decode,control,eq]

theorem restore {c : Host.Control} (ok : AfterArgs c) : (decode c).control = c := by
  rcases c with ((_ | (_ | _ | _)) | ⟨_,_,(_ | _ | _)⟩ | (_ | _ | _)) <;>
    first | exact ok.elim | rfl

def fields : Phase ≃ (Bool ⊕ (Byte × Byte × Bool) ⊕ Bool) where
  toFun
    | .evaluating b => .inl b
    | .delivering v k b => .inr (.inl (v,k,b))
    | .console b => .inr (.inr b)
  invFun
    | .inl b => .evaluating b
    | .inr (.inl (v,k,b)) => .delivering v k b
    | .inr (.inr b) => .console b
  left_inv p := by cases p <;> rfl
  right_inv z := by rcases z with _|(_|_) <;> rfl

end Phase

namespace Codec

def phase := (bit.either (((word 8).pair ((word 8).pair bit)).either bit)).change Phase.fields

def residualFields : ResidualState ≃ Frame × Phase where
  toFun s := (Frame.capture s.val,Phase.decode s.val.control)
  invFun p := ⟨p.1.restore p.2.control,p.1.closed _,p.2.valid⟩
  left_inv s := by
    apply Subtype.ext
    exact (congrArg (Frame.capture s.val).restore (Phase.restore s.property.2)).trans
      s.property.1.restore_capture
  right_inv p := Prod.ext rfl p.2.roundtrip

def residual := (frame.pair phase).change residualFields

def stateFields : Global.State ≃ ((ResidualState × Bool) ⊕ UInt32) where
  toFun
    | .live s b => .inl (s,b)
    | .stopped code => .inr code
  invFun
    | .inl (s,b) => .live s b
    | .inr code => .stopped code
  left_inv s := by cases s <;> rfl
  right_inv z := by cases z <;> rfl

def state := ((residual.pair bit).either uint32).change stateFields

end Codec
end Uxn.ZK.Proof.Logic
