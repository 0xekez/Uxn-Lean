import ZKVM.Proof.Executable.Tapes

/-!
Combine the exact coin schedule and the deterministic producer.
A terminating run emits the encoded receipt. On failure the controller
emits the empty string, which cannot decode as a receipt.
-/
namespace Uxn.ZK.Proof.Executable
open Compiler Compiler.Routine Compute Uxn.ZK.Proof.Stream Code Realization

def finish := (second.seq recover).seq join

def finishTime (b k : Nat) := 10*b+8+(3*b+3)+(4*k+4)+(10*k+9)

theorem finished (x y z : Bits) :
    finish.Acts ⟨frame (pair x y),[],frame z.reverse⟩ (finishTime x.length z.length) ()
      ⟨frame (pair z y),[],[]⟩ := by
  have drop := second_cost x y [] [] (frame z.reverse)
  have move := recovered (frame y) [] [] z
  have pack := joined [] [] [] z y
  simp only [List.append_nil] at drop move pack
  exact (drop.seq move).seq pack

def program (p q : Routine Unit) (d : Nat) :=
  ((((Request.prepare p).run.seq (Reservoir.program d)).seq finish.run).seq (q.seq unwrap).run)

def cost (d : Nat) (i : Request) (t : Nat) (y : Bits) :=
  i.setup + (i.blocks d).ticks + finishTime i.tag.length (i.blocks d).count + (t+(7*y.length+7))

theorem implemented {p q : Routine Unit} {d t : Nat} {i : Request} {r s : Coins}
    {g h : Oracle} {y : Bits}
    (start : (Request.prepare p).Acts ⟨i.data,[],[]⟩ i.setup ()
      ⟨frame (pair i.tag i.data),[],frame []⟩)
    (same : ∀ j, j < (i.blocks d).count → r (i.position j) = s j)
    (run : Sends (.oracle .readOnly) q (pair (tape s 0 (i.blocks d).count) i.data) g t y h) :
    Returns (program p q d) .readOnly i.data r g (cost d i t y) (some y,h) := by
  have eq : (i.blocks d).read (advance i.setup r) = tape s 0 (i.blocks d).count := by
    apply List.ext_getElem
    · simp
    intro j hj _
    rw [Timing.length] at hj
    simp only [Timing.read,tape,List.getElem_ofFn,Nat.zero_add,advance]
    rw [← Request.same hj]
    exact same _ hj
  have gen : Reservoir.Collect (Reservoir.program d) (i.blocks d)
      (frame (pair i.tag i.data)) [] (frame (pair i.tag i.data)) [] :=
    Reservoir.generated d i.tag i.data []
  have draw := gen (advance i.setup r) [] g
  rw [eq,List.append_nil] at draw
  have done := finished i.tag i.data (tape s 0 (i.blocks d).count)
  rw [tape_length] at done
  have prepared := ((start.runs .readOnly r g).seq draw).seq (done.runs .readOnly _ g)
  exact ⟨_,_,prepared.seq (run.unframe _),le_rfl,rfl⟩

theorem producer {d : Nat} {send : Trial → Bits} {after : Trial → Oracle}
    (run : Calls (source d) .readOnly (fun i => i.2.2) send after) :
    ∃ p k,
      ∀ (i : Request) (r s : Coins),
        (∀ j, j < (i.blocks d).count → r (i.position j) = s j) → ∀ g,
        Returns p .readOnly i.data r g (proverTime k i.n i.x i.w)
          (some (send (i,s,g)),after (i,s,g)) := by
  have output := run.fits
  obtain ⟨q,t,bound,pass⟩ := run
  obtain ⟨init,p,act⟩ := Request.prepared
  have charge : Fits (source d).toClock (fun j => cost d j.1 (t j) (send j)) := by
    have sizes := Request.volume d
    have tags := Fits.small (c := Request.clock) Request.tagSize
    have endCost : Fits Request.clock
        (fun i => finishTime i.tag.length (i.blocks d).count) := by
      unfold finishTime
      with_reducible
        repeat' first | assumption | apply Fits.const | apply Fits.add | apply Fits.left (Poly.const _)
    exact (((init.add (Request.elapsed d)).add endCost).map Prod.fst).add
      (bound.add ((Fits.left (Poly.const 7) output).add (Fits.const 7)))
  obtain ⟨k,clock⟩ := charge.degree
  refine ⟨program p q d,k,fun i r s same g => ?_⟩
  exact (implemented (r := r) (s := s) (act i) same (pass (i,s,g))).weaken (clock (i,s,g))

namespace Producer

variable (P : System)

def prove (n : Nat) (x : PublicInput) (w : Stdin) (r : Coins) :=
  P.prove n x w (r ∘ Request.position ⟨n,x,w⟩)

theorem decoded (i : Trial) : decode Receipt (some (message P i)) = (result P i).1 := by
  unfold message
  cases (result P i).1 with
  | some z => exact decode_receipt z
  | none => rw [decode_receipt_eq]; rfl

theorem machine (complete : Complete P) (failure : Rejects P) (plan : Ready P) :
    ∃ p k, ∀ e ≥ k,
      (∀ n (a : Run), Draws (p.eval .readOnly (System.ofMachines.proverTicks e n a.input a.stdin)
        (bits (n,a.input,a.stdin,a.input.steps))) (real P n a)) ∧
      ∀ v, (System.ofMachines p v e).prove = prove P := by
  obtain ⟨d,run⟩ := filled P complete failure plan
  obtain ⟨p,k,ok⟩ := producer run
  refine ⟨p.compile,k,fun e le => ?_⟩
  have time (i : Request) :
      proverTime k i.n i.x i.w < System.ofMachines.proverTicks e i.n i.x i.w :=
    slack (Nat.succ_pos _) (Size.Poly.two ..) le
  constructor
  · intro n a
    let i : Request := ⟨n,a.input,a.stdin⟩
    refine ⟨_,_,i.distinct d,fun r s same => funext fun g => ?_⟩
    exact ((ok i r s (fun j lt => same ⟨j,lt⟩) g).eval (time i)).trans (successful P complete n a s g)
  · intro v
    funext n x w r g
    let i : Request := ⟨n,x,w⟩
    let s := r ∘ i.position
    have eq := (ok i r s (fun _ _ => rfl) g).eval (time i)
    change (decode Receipt (p.compile.eval .readOnly (System.ofMachines.proverTicks e n x w)
      i.data r g).1,(p.compile.eval .readOnly (System.ofMachines.proverTicks e n x w)
      i.data r g).2) = result P (i,s,g)
    rw [eq]
    exact Prod.ext (decoded P _) rfl

end Producer

end Uxn.ZK.Proof.Executable
