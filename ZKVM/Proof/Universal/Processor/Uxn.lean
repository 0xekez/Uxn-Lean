import ZKVM.Proof.Universal.Assemble
import ZKVM.Proof.Universal.Processor.Circuit
import ZKVM.Proof.Universal.Relay.Host

/-! The general UXN transition argument. Every invocation has the
same CPU and controller. Only the grid dimensions, initialized memory,
argument lookup and public output depend on the invocation. -/
namespace Uxn.ZK.Proof.Universal
open Controller

private theorem log_poly : Size.Poly (fun _ x _ => x.logSteps) :=
  Size.Poly.base.mono (by intros; unfold Logic.Processor.size; omega)

def uxn : Processor where
  columns _ x _ := Grid.width x
  count _ x _ := 5842 + 38*x.logSteps
  widthPoly := by
    simp only [Grid.size]
    exact (Size.Poly.const 2159).add ((Size.Poly.const 6).mul log_poly)
  countPoly := (Size.Poly.const 5842).add ((Size.Poly.const 38).mul log_poly)
  build n c x y := Grid.core c (Limits.depth n x) x y
  pageCols _ := 1744
  hostCols x := Link.width x.logSteps
  routing n c x y := Relay.route c (Limits.depth n x) x y
  wires _ x _ := by rw [Grid.size,Link.size]; omega
  source n c x _ := Controller.source c (Limits.depth n x) x
  size _ _ _ _ := Grid.count ..
  honest n c _ _ _ rom path := Controller.honest (Limits.schedule n rom) c path
  sound n c _ y rom := Controller.sound (Limits.schedule n rom) c y

end Uxn.ZK.Proof.Universal
