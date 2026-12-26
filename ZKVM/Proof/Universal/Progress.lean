import ZKVM.Proof.Universal.Chronology

namespace Uxn.ZK.Proof.Universal.Controller
open Cpu Cpu.Air Cpu.PageUnit Cpu.SlotRouter AdjacentAir

open Geometry Slots
namespace Board
variable {x : PublicInput} {c h : Nat} {y : PublicOutput} {v : Board c h x}
    (ok : v.Checked y) (height : bootClockBits x ≤ h)
include ok

theorem gap {s : Status} {m n : Nat} (le : m ≤ n) (bound : n ≤ 2^h)
    (quiet : ∀ i : Fin (2^h), m ≤ i.val → i.val < n → enabled x i = false)
    (prior : v.link m = Link.encode _ _ s) : v.link n = Link.encode _ _ s := by
  induction n,le using Nat.le_induction with
  | base => exact prior
  | succ n le ih =>
    have h0 := ih (by omega) (fun i a b => quiet i a (by omega))
    exact (hold ok (quiet ⟨n,bound⟩ le (Nat.lt_succ_self _)) h0).1

theorem begins : v.link (startAt x h 0) = Link.encode _ _ (reset x) := by
  have upper : startAt x h 0 ≤ 2^h := by simp [startAt,Padding.base]
  apply gap ok (Nat.zero_le _) upper _ ok.initial
  intro i _ lt
  simp only [startAt,Nat.mul_zero,Nat.add_zero] at lt
  simp [enabled,Nat.not_le.mpr lt]

include height
theorem one (n : Fin x.steps) {s : Status} (prior : v.link (startAt x h n.val) = Link.encode _ _ s)
    (cur : current x n.val s) :
    let i := BootSlots.index height n 15
    ∃ u w q, Advances x y.exitCode (v.device i) s w q u ∧
      v.link (startAt x h (n.val+1)) = Link.encode _ _ u ∧
      Writes.Typed (v.host i).out.write w ∧ current x (n.val+1) u := by
  let i := BootSlots.index height n 15
  have eq : i.val = startAt x h n.val + 15 := by simp [i,startAt,BootSlots.index,add_assoc]
  have e : startAt x h (n.val+1) = i.val+1 := by rw [eq]; unfold startAt; omega
  have same : v.link i.val = Link.encode _ _ s := by
    apply gap ok (by omega) i.isLt.le _ prior
    intro j lo hi
    have align := aligned height
    have off : (Slots.slot j).val ≠ 15 := by
      simp only [Slots.slot]
      unfold startAt at eq lo
      omega
    simp [enabled,off]
  have mark : enabled x i = true := by simp [i,enabled_at]
  have t : tick x i = n.val := tick_at height _ _
  have next := commit ok height mark same (by rw [t]; exact cur)
  rw [t] at next
  rw [e]
  exact next

theorem chain {t left : Nat} {s : Status} (rem : t + left = x.steps)
    (prior : v.link (startAt x h t) = Link.encode _ _ s) (cur : current x t s) :
    ∃ ps : List Event, ps.length = left ∧ Audit x y.exitCode s ps ∧
      ∀ n : Fin x.steps, t ≤ n.val →
        let i := BootSlots.index height n 15
        (ps[n.val-t]?.map Event.device) = some (v.device i) ∧
        Writes.Typed (v.host i).out.write (ps[n.val-t]?.bind Event.write) := by
  induction left generalizing t s with
  | zero =>
    rw [Nat.add_zero] at rem
    subst t
    rw [end_at height] at prior
    have done := ok.endFlag
    rw [prior,Link.stopped_iff] at done
    exact ⟨[],rfl,done,fun n le => by omega⟩
  | succ left ih =>
    let i : Fin x.steps := ⟨t,by omega⟩
    obtain ⟨u,w,q,step,next,write,ready⟩ := one ok height i prior cur
    obtain ⟨ps,len,audit,rest⟩ := ih (t := t+1) (by omega) next ready
    let p : Event := ⟨v.device (BootSlots.index height i 15),w,q⟩
    refine ⟨p::ps,by simp [len],⟨u,step,audit⟩,?_⟩
    intro n le
    by_cases same : n.val = t
    · rw [show n = i from Fin.ext same,show i.val-t = 0 from Nat.sub_self t]
      exact ⟨rfl,write⟩
    · rw [show n.val-t = n.val-(t+1)+1 by omega,List.getElem?_cons_succ]
      exact rest n (by omega)
end Board


namespace Board
theorem finish {x : PublicInput} {c h : Nat} {y : PublicOutput} {v : Board c h x}
    (ok : v.Checked y) (height : bootClockBits x ≤ h) :
    ∃ rs, Links cpu x.steps (start x) false rs y ∧ Padding.Fits x rs ∧
      ∀ (n : Fin x.steps) (j : Fin 16),
        (v.device (BootSlots.index height n 15)).events[j.val]? =
          rs[n.val]?.bind (fun r => r.accesses[j.val]?) := by
  obtain ⟨ps,len,audit,read⟩ := chain ok height (Nat.zero_add x.steps) (begins ok) ⟨[],rfl⟩
  simp only [Nat.sub_zero,zero_le,forall_const] at read
  let events := scatter x h (fun i => ps[i]?.bind Event.write)
  have typed (i : Fin (2^h)) : Writes.Typed (v.host i).out.write (events i) := by
    cases en : enabled x i with
    | false =>
      obtain ⟨s,prior,_⟩ := reachable ok height i
      simpa only [events,scatter,en,Bool.false_eq_true,if_false] using (hold ok en prior).2
    | true =>
      have hit := of_decide_eq_true en
      have slot : Slots.slot i = 15 := Fin.ext hit.2
      have eq := in_suffix height hit.1
      rw [slot] at eq
      let n : Fin x.steps := ⟨tick x i,tick_limit height i⟩
      change i = BootSlots.index height n 15 at eq
      rw [eq]
      unfold events
      rw [scatter_at]
      exact (read n).2
  have out := ok.order events typed
  unfold events at out
  rw [Writes.writes,scatter_order height,ordered ps Event.write len.le] at out
  obtain ⟨rs,links,bound,eq⟩ := run len audit out
  refine ⟨rs,links,⟨links.bounded,bound⟩,?_⟩
  intro n j
  rw [← expand_at x.steps rs n j,← eq]
  have entry := congrArg (Option.map Data.events) (read n).1
  rw [Option.map_map] at entry
  unfold packets
  rw [List.getElem?_map]
  change _ = ((ps[n.val]?.map (Data.events ∘ Event.device)).getD [])[j.val]?
  rw [entry]
  rfl
end Board

end Uxn.ZK.Proof.Universal.Controller
