import ZKVM.Proof.Universal.Relay.Bundle

/-! The old relation and the narrower relation agree on honest
assignments at every challenge. For arbitrary assignments we charge
the three exceptional sets to the first challenge, together with the
existing multiset and ordered write checks. -/
namespace Uxn.ZK.Proof.Universal.Relay
open Cpu.Air AdjacentAir Geometry Peripherals
variable {c h k u w : Nat} {x : PublicInput}
variable {v : Core c h k x} (p : Routing v u w) (y : PublicOutput) (z : Scalar c h)

def pins (b : Before c h k) : Matrix c h 6 :=
  ![summary (pagePort p).input z b,summary (pagePort p).output z b,
    summary (hostPort p).input z b,summary (hostPort p).output z b,
    summary (mem c h k).input z b,summary (mem c h k).output z b]

def extend (t : Circuit.Witness c h (width h k) 8) : Circuit.Witness c h (width h k) 14 :=
  ⟨t.before,Memory.Prepared.stage (fun a => (t.after a,pins p a t.before))
    (fun r => Fin.append r.1 r.2)⟩

private theorem truncated (a : Matrix c h 8) (s : Matrix c h 6) :
    lower (Fin.append a s : Matrix c h (8+6)) = a := funext (Fin.append_left _ _)

theorem complete (b : Before c h k) (a : After c h)
    (ok : (layout v y z).Valid (Fin.append b a)) :
    (gates p y z).Valid (Fin.append b (Fin.append a (pins p z b))) := by
  obtain ⟨now,cpu,host,memory,scans⟩ := (original p y z b a).mp ok
  simp only [gates,bundle,Air.append_valid,current_iff,check_iff,scan_iff,truncated]
  refine ⟨now,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,scans⟩
  · exact (Fin.append_right a (pins p z b) (0 : Fin 6))
  · exact (Fin.append_right a (pins p z b) (1 : Fin 6))
  · exact fun i on t => Pair.check _ _ _ (cpu i on t)
  · exact (Fin.append_right a (pins p z b) (2 : Fin 6))
  · exact (Fin.append_right a (pins p z b) (3 : Fin 6))
  · exact fun i on t => Pair.check _ _ _ (host i on t)
  · exact (Fin.append_right a (pins p z b) (4 : Fin 6))
  · exact (Fin.append_right a (pins p z b) (5 : Fin 6))
  · exact fun i on t => Pair.check _ _ _ (memory i on t)

theorem honest {n s : Nat} (g : Circuit n c h (width h k) 14 s)
    (t : Circuit.Witness c h (width h k) 8)
    (same : ∀ z m, (gates p y z).Valid m → (g.gates z).Valid m)
    (ok : ∀ z, (layout v y z).Valid (Fin.append t.before (t.after z))) :
    g.Honest (extend p t) :=
  fun z => same z _ (complete p y z t.before (t.after z) (ok z))

theorem binding (b : Before c h k) :
    Outside (u+w+(33+h)) fun z : Scalar c h =>
      ∀ a : Matrix c h 14, (gates p y z).Valid (Fin.append b a) →
        (layout v y z).Valid (Fin.append b (lower a)) := by
  refine ((Outside.and ((pagePort p).exceptions b (active true))
    ((hostPort p).exceptions b (active false))).and
    ((mem c h k).exceptions b (active false))).mono le_rfl ?_
  rintro z ⟨⟨pageLink,hostLink⟩,memLink⟩ a valid
  simp only [gates,bundle,Air.append_valid,current_iff,check_iff,scan_iff] at valid
  obtain ⟨now,⟨_,_,cpu⟩,⟨_,_,host⟩,⟨_,_,memory⟩,scans⟩ := valid
  exact (original p y z b (lower a)).mpr ⟨now,pageLink cpu,hostLink host,memLink memory,scans⟩

end Uxn.ZK.Proof.Universal.Relay
