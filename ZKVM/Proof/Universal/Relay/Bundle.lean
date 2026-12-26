import ZKVM.Proof.Universal.Relay.Validity
import ZKVM.Proof.Universal.Relay.Peripheral

namespace Uxn.ZK.Proof.Universal.Relay
open Cpu.Air AdjacentAir Geometry Peripherals
variable {c h k u w : Nat} {x : PublicInput}
variable {v : Core c h k x} (p : Routing v u w) (y : PublicOutput) (z : Scalar c h)

def pagePort := p.page.pull (coreWire h k)
def hostPort := p.host.pull (coreWire h k)

def current (g : Gates c h (k+8)) : Gates c h (k+14) :=
  (restrict g (fun i => decide (i.val = 0))).rewire (old k)

def bundle (g : Gates c h (width h k+8)) : Gates c h (width h k+14) :=
  (current g).append <|
  (check (pagePort p) z 8 9 true).append <|
  (check (hostPort p) z 10 11 false).append <|
  (check (mem c h k) z 12 13 false).append (scan (scans c h) (width h k)).air

def gates := bundle p z (layout v y z)

theorem count : (gates p y z).count = v.layout.count + 246 + 3*h := by
  have n := Peripherals.count v y z
  change (layout v y z).count + (2 + (2 + (2 + 4))) = _
  omega

theorem locality (i : Fin (h+1)) (t : Scalar c h) (r)
    (b b' : Lane (Scalar c h) (width h k)) (a : Lane (Scalar c h) 14) :
    (gates p y z).run i t r (Fin.append b a) = (gates p y z).run i t r (Fin.append b' a) := by
  simp only [gates,bundle,Air.append]
  cases i using Fin.cases with
  | zero =>
    simp only [check_zero,scan_zero,current,Air.rewire,restrict,Fin.val_zero,decide_true,if_true]
    rw [zero p y z _ _ (Fin.append b a ∘ old _) (Fin.append b' a ∘ old _)]
  | succ i =>
    simp only [check_succ,scan_succ,current,Air.rewire,restrict,Fin.val_succ,Nat.succ_ne_zero,
      decide_false,Bool.false_eq_true,if_false,aux,Fin.append_right,right]

theorem project (b : Matrix c h k) (a : Matrix c h 14) :
    Fin.append b a ∘ old k = Fin.append b (lower a) := by
  funext i
  cases i using Fin.addCases <;> simp [old,front,eight,aux,lower]

def Local (g : Gates c h k) (m : Matrix c h k) := ∀ i, Vanish (g.values m 0 i)

theorem current_iff (g : Gates c h (k+8)) (b : Matrix c h k) (a : Matrix c h 14) :
    (current g).Valid (Fin.append b a) ↔ Local g (Fin.append b (lower a)) := by
  rw [current,Air.rewire_valid,project,valid_iff]
  simp [Local,Air.values,restrict,Vanish]

theorem read_append {l : Nat} (b : Matrix c h k) (a : Matrix c h l) (i : Row h) :
    line (Fin.append b a) i = Fin.append (line b i) (line a i) := by
  funext j
  cases j using Fin.addCases <;> simp [line]

theorem original (b : Before c h k) (a : After c h) :
    (layout v y z).Valid (Fin.append b a) ↔
      Local (layout v y z) (Fin.append b a) ∧
      Pair.At b (active true) (pagePort p).Links ∧
      Pair.At b (active false) (hostPort p).Links ∧
      Pair.At b (active false) (mem c h k).Links ∧
      Pair.At a (fun _ => True) (scans c h).Links := by
  rw [valid_iff]
  apply and_congr_right
  intro _
  have e (i : Fin h) (t : Row h) :
      (layout v y z).values (Fin.append b a) i.succ t =
        (layout v y z).run i.succ ((zone c h).privatePoint t)
          (line (Fin.append b a) t) (line (Fin.append b a) ((zone c h).source i.succ t)) := rfl
  simp only [e,read_append,spec p,Pair.At,gate,active,pagePort,hostPort,forall_and]
  constructor
  · rintro ⟨cpu,host,memory,scan⟩
    exact ⟨fun i on t => cpu i t (on trivial),fun i _ => host i,fun i _ => memory i,fun i _ => scan i⟩
  · rintro ⟨cpu,host,memory,scan⟩
    exact ⟨fun i t on => cpu i (fun _ => on) t,fun i => host i (by simp),
      fun i => memory i (by simp),fun i => scan i trivial⟩

end Uxn.ZK.Proof.Universal.Relay
