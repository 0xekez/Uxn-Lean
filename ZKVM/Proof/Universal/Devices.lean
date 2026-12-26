import ZKVM.Proof.Universal.ControlState
import ZKVM.Proof.Universal.Cpu.PageUnit

/-! Route the typed CPU, delivery and polling transactions back to the
host bus. The direction from a valid page to the bus runs no CPU code.
The converse uses the readings already present in the ordered trace. -/
namespace Uxn.ZK.Proof.Universal.Controller
open Cpu.PageUnit

def Follows (a : Data) (s : Console.State) : Prop :=
  match s.mode with
  | .reset | .eval _ => a.mode = .eval ∧ a.regs = s.regs
  | .deliver b k _ => a.mode = .deliver ∧ a.value = b ∧ a.kind = k
  | .poll _ => a.mode = .poll

def effect (args : List String) (a : Data) (s : Console.State) : Console.Result :=
  match s.mode with
  | .reset => Console.reset args.isEmpty a.retire
  | .eval k => Console.finish a.retire k
  | .deliver _ _ next => Console.deliver s.regs next
  | .poll next => Console.poll (Console.lookup args) s.regs a.status next

theorem transaction {a : Data} (args : List String) (s : Console.State)
    (valid : a.Valid) (h : Follows a s) :
    Bus.Matches (Console.action args s) a.events (effect args a s) := by
  rcases s with ⟨r,_|k|⟨b,d,k⟩|k⟩
  · obtain ⟨mode,regs⟩ := h
    dsimp only at regs
    subst r
    rw [Data.events,mode]
    exact Bus.Matches.map valid (Console.reset args.isEmpty)
  · obtain ⟨mode,regs⟩ := h
    dsimp only at regs
    subst r
    rw [Data.events,mode]
    exact Bus.Matches.map valid (fun t => Console.finish t k)
  · obtain ⟨mode,rfl,rfl⟩ := h
    rw [Data.events,mode]
    exact .write (.write .done)
  · change a.mode = .poll at h
    rw [Data.events,h]
    exact .read .done

def readOld (xs : List Access) (i : Nat) := (xs[i]?.map Access.old).getD 0

def make (s : Console.State) (xs : List Access) : Data :=
  match s.mode with
  | .reset | .eval _ =>
    ⟨s.regs,xs,(cpu s.regs).supply xs,.eval,0,0,0,0,0⟩
  | .deliver b k _ =>
    { Data.dummy with
      mode := .deliver
      value := b
      kind := k
      oldRead := readOld xs 0
      oldType := readOld xs 1 }
  | .poll _ => { Data.dummy with mode := .poll, status := readOld xs 0 }

theorem prepared {args : List String} {s : Console.State} {xs : List Access}
    {out : Console.Result} (m : Bus.Matches (Console.action args s) xs out) :
    (make s xs).Valid ∧ Follows (make s xs) s ∧ (make s xs).events = xs ∧
      effect args (make s xs) s = out := by
  rcases s with ⟨r,_|k|⟨b,d,k⟩|k⟩
  · obtain ⟨t,hit,rfl⟩ := (Bus.matches_map _ (Console.reset args.isEmpty) _ _).mp m
    simp only [make,hit.supply_eq]
    exact ⟨hit,⟨rfl,rfl⟩,rfl,rfl⟩
  · obtain ⟨t,hit,rfl⟩ := (Bus.matches_map _ (fun t => Console.finish t k) _ _).mp m
    simp only [make,hit.supply_eq]
    exact ⟨hit,⟨rfl,rfl⟩,rfl,rfl⟩
  · cases m with | write m =>
      cases m with | write m =>
        cases m
        exact ⟨Data.dummy_valid,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  · cases m with | read m =>
      cases m
      exact ⟨Data.dummy_valid,rfl,rfl,rfl⟩

/-- One completed 16-slot page. The optional write and argument
request are the only public lookup events in this page. -/
inductive Advances (x : PublicInput) (exit : UInt32) (a : Data) :
    Status → Option Host.Write → Option Arguments.Packet → Status → Prop
  | idle : a.mode = .idle → Advances x exit a none none none none
  | stop : Bus.Matches (Console.action x.args s) a.events (.stop exit) →
      Advances x exit a (some (s,eof)) none (Console.query x.args s.mode) none
  | move : Bus.Matches (Console.action x.args s) a.events (.move next w.toList) →
      Advances x exit a (some (s,eof)) w (Console.query x.args s.mode) (some (next,eof))
  | input : Bus.Matches (Console.action x.args s) a.events (.input r) →
      (eof = true → token = none) →
      Advances x exit a (some (s,eof)) none (Console.query x.args s.mode)
        (some (Console.read r token,token.isNone))

end Uxn.ZK.Proof.Universal.Controller
