import ZKVM.Proof.Universal.Wide.Native
import ZKVM.ZK

/-!
Zero-extend bit strings into a field element. The same decoder reads
shorter challenge strings and fixed-width field elements. Doubling the
extension degree rounds the capacity up by at most a factor of two.
-/
namespace Uxn.ZK.Proof.Proximity.Binary
variable (f : Binary)

def write (x : f.K) : Bits := List.ofFn (f.encode.symm x)

def read (d : Bits) : f.K := f.encode (fun i => d[i.val]?.getD false)

theorem write_length (x : f.K) : (f.write x).length = f.width := List.length_ofFn

theorem read_write (x : f.K) : f.read (f.write x) = x := by
  unfold read write
  apply f.encode.symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  simp [i.isLt]

theorem read_first (x : f.K) (t : Bits) : f.read (f.write x ++ t) = x := by
  refine Eq.trans ?_ (f.read_write x)
  unfold read
  apply congrArg f.encode
  funext i
  rw [List.getElem?_append_left (by rw [f.write_length]; exact i.isLt)]

theorem read_injective {l : Nat} (fits : l ≤ f.width) {x y : Bits}
    (hx : x.length = l) (hy : y.length = l) (eq : f.read x = f.read y) : x = y := by
  apply List.ext_get (hx.trans hy.symm)
  intro i hi hj
  have atBit := congrFun (f.encode.injective eq) ⟨i,by omega⟩
  simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at atBit
  exact atBit

def fitting (l : Nat) := Packed.binary (Packed.correct ((l-1).log2+1))

/-- Small tower descriptions are shared between all field calls. The
unbounded path constructs the same description on demand. -/
private def smallFields : Vector Binary 10 :=
  Vector.ofFn fun i => Uxn.ZK.Proof.Universal.Wide.native i.val

private def shared (l : Nat) : Binary :=
  let i := (l-1).log2+1
  if h : i < 10 then smallFields[i] else Packed.binary (Packed.correct i)

@[csimp] theorem fitting_shared : fitting = shared := by
  funext l
  simp only [shared, fitting]
  split
  · rw [smallFields, Vector.getElem_ofFn, Uxn.ZK.Proof.Universal.Wide.native_eq]
  · rfl

theorem fitting_width (l : Nat) : (fitting l).width = 2^((l-1).log2+1) :=
  tower_width _

theorem fits (l : Nat) : l ≤ (fitting l).width := by
  rw [fitting_width]
  have := Nat.lt_log2_self (n := l-1)
  omega

theorem upper {l : Nat} (pos : 0 < l) : (fitting l).width ≤ 2*l := by
  rw [fitting_width,Nat.pow_succ']
  by_cases eq : l-1 = 0
  · rw [eq]; exact Nat.mul_le_mul_left _ pos
  · exact Nat.mul_le_mul_left _ ((Nat.log2_self_le eq).trans (Nat.sub_le _ _))

end Uxn.ZK.Proof.Proximity.Binary
