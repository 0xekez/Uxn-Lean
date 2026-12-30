import ZKVM.Transparent.Weights
import ZKVM.Transparent.GuardFold

/-! A CPU page uses 1,605 common columns on both sides of its link.
Compute their weighted sum once per instruction, including a single
shared value for the stopped state. The other terms use the original
two ports of widths 96 and 43. -/
namespace Uxn.ZK.Transparent.PageSummary
open Proof.Universal Proof.Universal.Geometry Proof.Universal.Controller
open Proof.Universal.Cpu Proof.Universal.Cpu.Air Proof.Universal.AdjacentAir
open private Weights.run Weights.linear from ZKVM.Transparent.Weights
open private GuardFold.append from ZKVM.Transparent.GuardFold

section
variable {K : Type} [Field K] [DecidableEq K] {m : Nat}

def powers (z b : K) (n : Nat) := List.ofFn fun i : Fin n => b*z^i.val

def dot (ws : List K) (v : Lane K m) := Weights.run ws (List.ofFn v) 0

theorem dot_eq (z b : K) (v : Lane K m) :
    dot (powers z b m) v = b * fold z (List.ofFn v) := by
  rw [dot,powers,Weights.linear,zero_add]

structure Plan (K : Type) where
  product : List K
  body : List K
  signals : List K

def prepare (z : K) : Plan K :=
  ⟨powers z 1 96,powers z (z^96) 1605,powers z (z^96*z^1605) 43⟩

def join (q : Plan K) (mid : K) (a : Lane K 96) (b : Lane K 43) :=
  dot q.product a + mid + dot q.signals b

theorem join_eq (z : K) (a : Lane K 96) (v : Lane K 1605) (b : Lane K 43) :
    join (prepare z) (dot (prepare z).body v) a b =
      fold z (List.ofFn (Fin.append (Fin.append a v) b)) := by
  simp only [join,prepare,dot_eq,one_mul,List.ofFn_fin_append,GuardFold.append,
    List.length_append,List.length_ofFn,pow_add]

end

variable {c h d : Nat}

structure Index (K : Type) where
  entries : Array K
  stopped : K

def index (p : CacheTable.Pages (Scalar c h) d) (ws : List (Scalar c h)) : Index (Scalar c h) :=
  ⟨p.entries.map (fun v => dot ws v.primary.get),dot ws p.stopped.primary.get⟩

def Index.read (q : Index K) (n : Nat) := q.entries[n]?.getD q.stopped

theorem read_eq (p : CacheTable.Pages (Scalar c h) d) (ws : List (Scalar c h)) (n : Nat) :
    (index p ws).read n = dot ws (p.atTick n).primary.get := by
  simp only [index,Index.read,CacheTable.Pages.atTick,Array.getElem?_map]
  cases p.entries[n]? <;> rfl

abbrev Part (c h m : Nat) := Port (Scalar c h) Cpu.PageUnit.width m

def mainPort (c h : Nat) : Part c h 1605 := Port.pick (PageUnit.cpuCols ∘ Repeated.primary)

theorem mainPort_eq (p : CacheTable.Cached (Scalar c h) d) (i : Fin 16) :
    (mainPort c h).run (p.cpu i) = p.primary.get := by
  funext j
  have e : PageUnit.cpuCols (Repeated.primary j) = Fin.castAdd 256 j := Fin.ext rfl
  simp only [mainPort,Port.pick,Function.comp_apply,e,CacheTable.Cached.cpu,Fin.append_left]

def product (c h : Nat) := Slots.Product.kernel (Repeated.multiplier.map PageUnit.cpuCols) c h

def signals (c h : Nat) := SlotRouter.kernel PageUnit.row.slots PageUnit.ctrl
  PageUnit.aux PageUnit.slot c h

def apply (q : Plan (Scalar c h)) (u : Part c h 96) (w : Part c h 43)
    (p : CacheTable.Cached (Scalar c h) d) (mid : Scalar c h) (i : Fin 16) :=
  let row := p.cpu i
  join q mid (u.run row) (w.run row)

theorem apply_eq (z : Scalar c h) (u : Part c h 96) (w : Part c h 43)
    (p : CacheTable.Cached (Scalar c h) d) (i : Fin 16) :
    apply (prepare z) u w p (dot (prepare z).body p.primary.get) i =
      Relay.digest ((u.append (mainPort c h)).append w) z (p.cpu i) := by
  rw [Relay.digest_eq,apply,join_eq,Relay.sumAt]
  simp only [Port.append,mainPort_eq]

end Uxn.ZK.Transparent.PageSummary
