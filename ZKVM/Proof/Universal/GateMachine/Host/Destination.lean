import ZKVM.Proof.Universal.GateMachine.Host.Build

/-! Each arm computes a next link, write packet and query bit.
The argument cursor can be selected or advanced without conversion
to a unary number. -/
namespace Uxn.ZK.Proof.Universal.GateMachine.Host
open Compute Arithmetic Proximity Controller
open Producer.Peripherals (byteLane)
variable {I : Type} {u : Env I} {f : I → Binary} {d : I → Nat}
    {p : (i : I) → Context (f i).K (d i)}

theorem retired (r : Ready u f) (data : Facts u f p)
    {v : (i : I) → Phase (f i).K (d i)} (mode : PhaseVec u f v) :
    ResultData u f (fun i => (p i).retired (v i)) :=
  ⟨link data.cpu.final data.now.eof mode,data.cpu.write,r.zero⟩

theorem send (r : Ready u f) (data : Facts u f p)
    {x y : (i : I) → Fin 8 → (f i).K} {w : (i : I) → Work (f i).K (d i)}
    (v : Vec u f x) (k : Vec u f y) (job : WorkVec u f w) :
    ResultData u f (fun i => (p i).send (x i) (y i) (w i)) :=
  ⟨link data.now.regs data.now.eof (emit r v k job),Vec.constant (.const _ 10) r.zero,r.one⟩

theorem ending (r : Ready u f) (data : Facts u f p)
    {x : (i : I) → (f i).K} (endFlag : Value u f x) :
    ResultData u f (fun i => (p i).ending (x i)) :=
  quiet r (link data.now.regs endFlag (emit r (byteLane r (Fixed.const _ 10#8))
    (byteLane r (Fixed.const _ 4#8)) (finish r (Vec.size data.index))))

theorem destination {empty : I → Bool} (r : Ready u f) (data : Facts u f p)
    (flag : Bit u empty) (a : Arm) :
    ResultData u f (fun i => (p i).destination (empty i) a) := by
  have num := Vec.size data.index
  have zeros := Vec.constant num r.zero
  have stdin := input r num
  have kind (k : BitVec 8) := byteLane r (Fixed.const _ k)
  cases a with
  | hold => exact quiet r data.now.words
  | padding | halt => exact quiet r (ended r num)
  | execute => exact retired r data data.now.phase
  | resetStop => exact retired r data (polling r (finish r num))
  | resetStart => exact retired r data (polling r (workIf flag stdin (workArg r zeros zeros)))
  | resume => exact retired r data (polling r data.now.work)
  | bypass => exact quiet r (link data.now.regs data.now.eof (polling r data.now.work))
  | invoke => exact quiet r (link data.now.invoke data.now.eof (running r data.now.work))
  | argument => exact send r data data.payload (kind 2#8) (workArg r data.now.index data.offset)
  | separator status last =>
    cases last
    · exact send r data (kind 10#8) (kind 3#8) (workArg r data.index zeros)
    · exact send r data (kind 10#8) (kind 4#8) stdin
  | interrupted => exact ending r data data.now.eof
  | endOfFile => exact ending r data r.one
  | getByte => exact quiet r (link data.now.regs r.zero (emit r data.payload (kind 1#8) stdin))

end Uxn.ZK.Proof.Universal.GateMachine.Host
