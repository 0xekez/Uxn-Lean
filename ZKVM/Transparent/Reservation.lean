import ZKVM.Transparent.Expand
import ZKVM.Transparent.Privacy

/-! Reserve only the short seed on the machine's private tape. On
successful executions populate the established template with a linear
scan, then invoke the same deterministic transcript producer. Unused
answers at the end of the scan are discarded. -/
namespace Uxn.ZK.Transparent.Expanded
open Proof.Compute
open Proof.Stream
open Proof.Universal
open Proof.Drawing
open Proof.Sources (Production)

def address (n : Nat) (x : PublicInput) (r : Coins) :=
  key (width n x.logSteps) (tag n (secret n r))

abbrev Length := Production → Nat

def supply (l : Length) : Proof.System where
  prove n x w r g :=
    match ok : Interpreter.execute x w with
    | none => (none,g)
    | some y =>
      let a : Run := ⟨x,w,y,(Interpreter.execute_iff ..).mp ok⟩
      let f := address n x r
      (raw execution uxn.argument).prove n x w (draw f g) (advance f g (l (n,a)))
  verify := check uxn.argument

variable (l : Length)

theorem supplied (n : Nat) (a : Run) (r : Coins) (g : Proof.Oracle) :
    (supply l).prove n a.input a.stdin r g =
      (raw execution uxn.argument).prove n a.input a.stdin (draw (address n a.input r) g)
        (advance (address n a.input r) g (l (n,a))) := by
  have finished := (Interpreter.execute_iff ..).mpr a.finished
  simp only [supply]
  split
  · grind
  · rename_i y eq
    have := Option.some.inj (eq.symm.trans finished)
    subst y
    rfl

theorem accepts : Proof.Complete (supply l) := by
  intro n a r g
  rw [supplied]
  exact Proof.Universal.complete execution uxn.argument uxn.algebra n a _ _

theorem rejects : Proof.Executable.Producer.Rejects (supply l) := by
  intro i h
  simp only [supply]
  split
  · rfl
  · rename_i _ eq
    simp [eq] at h

private theorem method {p : Production → Plan} (plan : Proof.Drawing.Written Proof.Sources.prove p)
    {y : Trial Production → Bits} {h : Trial Production → Proof.Oracle}
    (run : Proof.Stream.Calls plan.source .readOnly (fun j => j.2.2) y h)
    (eq : ∀ i r g, (some (y (i,r,g)),h (i,r,g)) = original i.1 i.2 r g) :
    Proof.Executable.Producer.Ready (supply (fun i => (code (p i)).length)) := by
  have head := Proof.Sources.prove_header.1
  have n := head.security
  have len := (Counter.const _ 3).mul n
  have d := (Counter.const _ 64).add
    ((Counter.const _ 16).mul ((n.add head.log).add (Counter.const _ 2)))
  have slots := (Generate.bits len).written
  have seed : Proof.Stream.Produces slots.source (fun i => secret i.1.1 i.2.1) :=
    slots.result.congr fun i => by
      simpa only [secret,Nat.zero_add] using (Fills.fresh i.2.1 0 (3*i.1.1)).data
  have start := ((Proof.Stream.Produces.const slots.source [false,false,true]).append
    (n.code.pull slots.link)).append seed
  have short : Poly slots.source.scale (fun i => (tag i.1.1 (secret i.1.1 i.2.1)).length) := by
    simp only [tag,secret,List.length_append,Proof.Privacy.nat_length,List.length_ofFn]
    exact (((Poly.const 3).add (n.poly.add (.const 1))).add len.poly).map Prod.fst
  have read := Proof.Stream.Produces.pull (x := fun i => code (p i)) plan slots.link
  have scan := scanned (fun i => i.2.2) (d.pull slots.link) start short read.length
  let f (i : Trial Production) := address i.1.1 i.1.2.input i.2.1
  let after (i : Trial Production) := advance (f i) i.2.2 (code (p i.1)).length
  let use (i : Trial Production) : Trial Production := (i.1,draw (f i) i.2.2,after i)
  refine ⟨_,slots,fun i => y (use i),fun i => h (use i),?_,?_⟩
  · apply scan.bind
    intro J e a link bits
    have raw : Proof.Drawing.Written e (fun j => p (a j).1) := read.pull link
    have filled := Proof.Executable.Fill.provided raw (r := fun j => (use (a j)).2.1)
      (n := fun j => (code (p (a j).1)).length) bits (fun j => by
        rw [code_length]; have := Proof.Executable.needed (p (a j).1); omega)
    have l : Link plan.source e (fun j => use (a j)) :=
      ⟨filled.pair (slots.link.trans link).read,link.scale,link.span⟩
    exact run.pull l
  · intro i r g
    simp only [Proof.real,supplied]
    exact eq i (draw (f (i,r,g)) g) (after (i,r,g))

theorem ready : ∃ l, Proof.Executable.Producer.Ready (supply l) := by
  obtain ⟨p,plan,_,_,run,eq⟩ := (uxn_programs uxn_local uxn_stream).prove
  exact ⟨fun i => (code (p i)).length,method plan run eq⟩

end Uxn.ZK.Transparent.Expanded
