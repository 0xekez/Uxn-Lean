import ZKVM.Proof.Universal.Console

/-! Public argument cells. At most one cursor advances in a host tick.
Truncating both coordinates at the time limit keeps the address width
independent of public input length. The verifier only scans actual bytes
and the ends of actual arguments. -/
namespace Uxn.ZK.Proof.Universal.Arguments

structure Packet where
  index : Nat
  offset : Nat
  cell : Console.Cell
  deriving DecidableEq, Inhabited

def chunk (steps i : Nat) (last : Bool) (bytes : Array UInt8) : List Packet :=
  List.ofFn fun j : Fin (min steps (bytes.size+1)) =>
    ⟨i,j.val,⟨bytes[j.val]?.getD 0,last⟩⟩

def table (x : PublicInput) : List Packet :=
  let a := x.args.toArray
  (List.ofFn fun i : Fin (min x.steps a.size) =>
    chunk x.steps i.val (decide (a.size ≤ i.val+1)) ((a[i.val]?.getD "").toUTF8.data)).flatten

variable {x : PublicInput} {p : Packet}

private theorem last_eq (a : List String) (i : Nat) :
    decide (a.length ≤ i) = (a.drop i).isEmpty := by
  rw [Bool.eq_iff_iff]
  simp

theorem mem_iff : p ∈ table x ↔
    p.index < min x.steps x.args.length ∧
    p.offset < min x.steps ((Console.current x.args p.index).length+1) ∧
    p.cell = Console.lookup x.args p.index p.offset := by
  simp only [table,List.mem_flatten,List.mem_ofFn,List.size_toArray,List.getElem?_toArray]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,m⟩
    simp only [chunk,List.mem_ofFn] at m
    obtain ⟨j,rfl⟩ := m
    refine ⟨i.isLt,?_,?_⟩
    · simpa [Console.current] using j.isLt
    · simp [Console.current,Console.lookup,last_eq]
  · rintro ⟨i,j,cell⟩
    refine ⟨_,⟨⟨_,i⟩,rfl⟩,?_⟩
    simp only [chunk,List.mem_ofFn]
    refine ⟨⟨p.offset,by simpa [Console.current] using j⟩,?_⟩
    cases p
    simp_all [Console.current,Console.lookup,last_eq]

theorem bounds (m : p ∈ table x) : p.index < x.steps ∧ p.offset < x.steps :=
  ⟨lt_of_lt_of_le (mem_iff.mp m).1 (min_le_left ..),
    lt_of_lt_of_le (mem_iff.mp m).2.1 (min_le_left ..)⟩

theorem lookup_of_mem (m : p ∈ table x) :
    p.cell = Console.lookup x.args p.index p.offset := (mem_iff.mp m).2.2

end Uxn.ZK.Proof.Universal.Arguments
