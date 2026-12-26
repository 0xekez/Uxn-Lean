import ZKVM.Interpreter.Prefix

/-!
Public preprocessing. Reset and argument callbacks depend only on the
ROM and arguments, so the verifier has their exact time and writes.
After this point stdin is the only external stream. Divergence before
stdin, an oversized ROM or a missed deadline makes the claim invalid.
-/
namespace Uxn.ZK.Proof.Global
open Interpreter (ResidualState residual)
open Interpreter (timedReader timed_iff timed_marked Annotates markTick markWrite)

structure Start where
  host : ResidualState
  ticks : Nat
  writes : List Host.Write

private def unpack : List Host.Write → Nat × List Host.Write
  | [] => (0,[])
  | .stdout 0 :: tail =>
    let (n,ws) := unpack tail
    (n+1,ws)
  | _ :: b :: tail =>
    let (n,ws) := unpack tail
    (n,b :: ws)
  | [_] => (0,[])

private theorem unpack_marked {xs ws : List Host.Write} {n : Nat}
    (a : Annotates xs n ws) : unpack xs = (n,ws) := by
  induction a with
  | nil => rfl
  | tick _ ih => rw [markTick,unpack,ih]
  | emit _ ih => rw [markWrite,unpack,ih]; decide

def start (x : PublicInput) : Option Start :=
  if fit : x.rom.size ≤ 0xff00 then
    let p := timedReader.read ⟨x.rom,fit⟩ x.args
    let (spent,ws) := unpack p.2
    match residual p.1 with
    | none => none
    | some s => if spent ≤ x.steps then some ⟨s,x.steps-spent,ws⟩ else none
  else none

theorem start_iff (x : PublicInput) (w : Stdin) (y : PublicOutput) :
    Executes x w y ↔ ∃ p rest, start x = some p ∧ y.writes = p.writes ++ rest ∧
      Finishes p.ticks p.host.val w ⟨rest,y.exitCode⟩ := by
  obtain ⟨ws,code⟩ := y
  change (x.rom.size ≤ 0xff00 ∧ Finishes x.steps (Host.initialState x.rom x.args) w ⟨ws,code⟩) ↔ _
  unfold start
  split
  · next fit =>
    let rom : Interpreter.Stream.Rom := ⟨x.rom,fit⟩
    obtain ⟨n,pre,ann⟩ := timed_marked rom x.args
    dsimp only
    rw [and_iff_right fit,timed_iff rom x.args,unpack_marked ann]
    dsimp only
    constructor
    · rintro ⟨t,seen,rest,s,m,log,output,live,len,run⟩
      obtain ⟨rfl,rfl⟩ := log.unique ann
      rw [live]
      dsimp only
      rw [if_pos (by omega : t ≤ x.steps)]
      exact ⟨⟨s,x.steps-t,seen⟩,rest,rfl,output,by
        change Finishes (x.steps-t) s.val w _
        rwa [show x.steps-t = m by omega]⟩
    · rintro ⟨p,rest,ok,output,run⟩
      split at ok
      · contradiction
      · next s live =>
        split at ok
        · cases ok
          exact ⟨n,pre,rest,s,x.steps-n,ann,output,live,by omega,run⟩
        · contradiction
  · next tooBig => simp [tooBig]

end Uxn.ZK.Proof.Global
