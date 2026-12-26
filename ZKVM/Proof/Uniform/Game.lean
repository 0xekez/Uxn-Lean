import ZKVM.Proof.Uniform.Choose

/-!
Unfold both tape splits in distinguish. The observer and chooser
coins can be fixed arbitrarily. Only the oracle and producer tapes
need to be coupled. Account for all four rounding terms.
-/
namespace Uxn.ZK.Proof.Uniform
open RO

def observeBits (m : Nat) := m/2/2
def chooseBits (m : Nat) := (m+1)/2/2
def oracleBits (m : Nat) := ((m+1)/2+1)/2
def produceBits (m : Nat) := (m/2+1)/2

theorem four (m : Nat) (f : Coins → Coins → Coins → Coins → Nat) :
    tally m (fun r => f r.split.2.split.2 r.split.1.split.2 r.split.1.split.1 r.split.2.split.1) =
      tally (observeBits m) fun s => tally (chooseBits m) fun c =>
        tally (oracleBits m) fun h => tally (produceBits m) fun p => f s c h p := by
  rw [split m (fun a b => f b.split.2 a.split.2 a.split.1 b.split.1)]
  rw [split (m/2) (fun p s => tally ((m+1)/2) (fun a => f s a.split.2 a.split.1 p))]
  apply congrArg (tally (observeBits m))
  funext s
  rw [commute _ _ (fun p a => f s a.split.2 a.split.1 p)]
  exact split _ (fun o c => tally _ (fun p => f s c o p))

def evaluate (w : Cost.PPT) (n : Nat) (x : PublicInput) (saved : ByteArray)
    (s : Coins) (out : Option Bits × Oracle) :=
  match out.1 with
  | none => false
  | some data =>
    (w.eval .readOnly (Code.bits (n,x,saved) ++ data) s out.2).1 == some [true]

noncomputable def continueWith (w : Cost.PPT) (n v : Nat) (P : Producer) (s : Coins)
    (msg : Option Bits) (g : Oracle) :=
  match Code.decode (Run × ByteArray) msg with
  | none => 0
  | some (run,saved) => tally v fun p => (evaluate w n run.input saved s (P n run p g)).toNat

def selectRun (a : Cost.PPT) (n : Nat) (c : Coins) := a.eval .readOnly (Code.bits n) c

noncomputable def trial (a w : Cost.PPT) (n m : Nat) (P : Producer) (s c : Coins) :=
  tally (oracleBits m) fun o =>
    play (selectRun a n c) (continueWith w n (produceBits m) P s) {tape := o}

theorem count (a w : Cost.PPT) (n m : Nat) (P : Producer) :
    Game.wins m (distinguish a w P n) =
      tally (observeBits m) fun s => tally (chooseBits m) (trial a w n m P s) := by
  let f := fun s c o p =>
    let out := selectRun a n c {tape := o}
    match Code.decode (Run × ByteArray) out.1 with
    | none => 0
    | some (run,saved) => (evaluate w n run.input saved s (P n run p out.2)).toNat
  have eq (r : Coins) : (distinguish a w P n r).toNat =
      f r.split.2.split.2 r.split.1.split.2 r.split.1.split.1 r.split.2.split.1 := by
    simp only [distinguish,f,selectRun,evaluate]
    generalize a.eval _ _ _ _ = out
    cases out
    generalize Code.decode (Run × ByteArray) _ = msg
    rcases msg with _ | ⟨run,saved⟩
    · rfl
    · dsimp only
      generalize P _ _ _ _ = ans
      obtain ⟨_|_,g⟩ := ans <;> rfl
  rw [← tally_wins]
  simp only [eq]
  rw [four m f]
  congr 1
  funext s
  congr 1
  funext c
  rw [trial]
  congr 1
  funext o
  simp only [f,play,continueWith]
  split
  · simp [tally]
  · rfl

end Uxn.ZK.Proof.Uniform
