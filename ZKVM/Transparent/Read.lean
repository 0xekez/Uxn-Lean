import ZKVM.Transparent.Span

/-! Access payloads in place for the quotient and translated
neighbours, including short fields and out-of-range requests. -/
namespace Uxn.ZK.Transparent.Span
open Proof.Universal Proof.Universal.Geometry
open private Circuit.draw from ZKVM.Proof.Universal.Random
open private Scale.Inspect.translated from ZKVM.Proof.Universal.Scale.VerifySample

variable (c h : Nat) (s : Span) (j : Nat)

theorem atIndex : Scale.scalar c h s.packed j =
    (FieldAt c h).encode fun i =>
      s.bits.toArray[j*(FieldAt c h).width+i.val]?.getD false := by
  simp only [Scale.scalar_eq,Circuit.wordDraw_eq,Circuit.draw,packed_eq,Lanes.tape,
    List.getElem?_toArray]

theorem readAt :
    Scale.scalar c h s.packed j = Circuit.readAt (FieldAt c h) s.bits j := by
  simp only [atIndex,Circuit.readAt,Proof.Proximity.Binary.read,
    List.getElem?_toArray,List.getElem?_drop]

private def zero : Span := ⟨⟨.empty,0⟩,0⟩

@[noinline] def load (m : Nat) : Vector (Scalar c h) m :=
  let b := s.packed
  Vector.ofFn fun i => Scale.scalar c h b i.val

theorem load_eq (m : Nat) :
    load c h s m = Circuit.load (FieldAt c h) m s.bits := by
  simp only [load,atIndex,Circuit.load]

variable (k l m : Nat) (data : List Span)

@[noinline] def translate : Vector (Fin (k+l) → Scalar c h) m :=
  let a := data.toArray
  let rows := Vector.ofFn fun i : Fin m => (a[i.val]?.getD zero).load c h l
  let blank := Circuit.unpack (FieldAt c h) k []
  Vector.ofFn fun i => Fin.append blank (rows.get i).get

theorem translate_eq : translate c h k l m data =
    Scale.Inspect.translated (FieldAt c h) k l m (data.map bits) := by
  have elem (i : Nat) :
      (data.toArray[i]?.getD zero).bits = (data.map bits).toArray[i]?.getD [] := by
    simp only [List.getElem?_toArray,List.getElem?_map]
    cases data[i]? <;> rfl
  simp only [translate,Scale.Inspect.translated,load_eq,elem]

end Uxn.ZK.Transparent.Span
