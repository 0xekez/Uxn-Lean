import ZKVM.Proof.Universal.GateMachine.Public
import ZKVM.Proof.Universal.Producer.Peripherals.Base

/-! Emit the public boot writes, including all bytes of an oversized
ROM. The physical address counter wraps modulo 2^16 as in boot. -/
namespace Uxn.ZK.Proof.Universal.GateMachine
open Compute Compiler Sources Uxn.ZK.Proof.Stream
open Producer.Peripherals (accessRegister)
open private flag load romByte from ZKVM.Proof.Universal.Boot
variable {I : Type} {e : Source I} {u : Env I} {n : I → Nat} {x : I → PublicInput}

private theorem word (data : Digits u (fun _ => 16) n) :
    Fixed u (fun i => BitVec.ofNat 16 (n i)) := by
  refine ⟨_,16,data,fun _ => (digits_length ..).le,?_⟩
  intro i j eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hi
  have b := congrFun (List.ofFn_injective eq) ⟨k,hi⟩
  simpa only [BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and,Routing.bits] using b

private theorem byte (x : PublicInput) (j : Fin x.rom.data.toList.length) :
    romByte x j.val = (x.rom.data.toList.get j).toBitVec := by
  have h : j.val < x.rom.size := by simp
  rw [romByte,getElem?_pos x.rom j.val h,List.get_eq_getElem,Array.getElem_toList]
  rfl

private theorem range (x : PublicInput) :
    List.ofFn (fun j : Fin x.rom.data.toList.length => load x j.val) =
      (List.range x.rom.size).map (load x) := by
  apply List.ext_getElem
  · simp
  intro i h k
  simp

theorem bootData (rom : Stream.Produces e (fun i => Code.bits (x i).rom))
    (empty : Flag e (fun i => (x i).args.isEmpty)) :
    Stream.Produces e (fun i => pack (boot (x i)) accessRegister.put) := by
  let xs := fun i => (x i).rom.data.toList
  let row := fun i j => octet ((xs i).get j)
  let out := fun i (j : Fin (xs i).length) =>
    Compiler.frame (accessRegister.put (load (x i) j.val))
  let s := fun (_ : I) j => digits 16 (256+j)
  have data := Parse.bytes.read (x := xs) rom
  have input : Stream.Produces e (fun i => records (List.ofFn (row i))) := by
    refine data.congr fun i => ?_
    rw [show row i = octet ∘ (xs i).get from rfl,← List.map_ofFn,List.ofFn_get]
    simp only [pack,records,List.flatMap_map]
  have run : Stream.Produces e (fun i => pair (blocks (out i)) (s i (xs i).length)) := by
    refine Stream.Produces.pass (Params.empty e).data (Params.empty e).scale
      (.const e (digits 16 256)) input data.rows
      ⟨_,Poly.const 16,fun _ _ _ => (digits_length ..).le⟩
      ((Poly.const 8).mono (fun _ => (octet_size _).le)) ?_
    intro J a g j _ prev bits
    have count : Digits a (fun _ => 16) (fun i => 256+(j i).val) := prev
    have b := Fixed.get (x := fun i => (xs (g i)).get (j i)) Register.byte bits
    have active := ((word count).pair b).compute (fun p => accessRegister.put
      ⟨.ram p.1,0,p.2.toBitVec⟩)
    refine (framed active).pair count.succ |>.congr ?_
    intro i
    simp only [out,s,load,byte,xs,Nat.add_assoc]
  have last := Register.bit.compute (e := e) (x := fun i => (x i).args.isEmpty) empty
    (fun b => Compiler.frame (accessRegister.put ⟨.port Host.Port.Console.type,0,if b then 0 else 1⟩))
  refine (run.first.append last).congr ?_
  intro i
  simp only [boot,← range,pack,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,flag]
  simp only [List.flatMap_def,List.map_ofFn,blocks,out]
  rfl

end Uxn.ZK.Proof.Universal.GateMachine
