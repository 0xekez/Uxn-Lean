import ZKVM.Proof.Universal.Fri
import ZKVM.Proof.Size.Budget

/-!
Position-dependent bounds for serialized transcripts. Only one scalar
is opened at a FRI layer, while the earlier layers carry whole rows.
The position and tree ID of each packet both have unary encodings.
-/
namespace Uxn.ZK.Proof.Universal.Fri.Budget
open Proximity Protocol Size

def layer (id height leaf extra : Nat) : Cap :=
  ⟨id,height,leaf,1,extra⟩

def foldCap (n H w i : Nat) : Cap :=
  layer (H+3-i) (i+3) w (FriSupport.foldExtra n 0 H)

def lastCap (n H w : Nat) : Cap :=
  ⟨H+3,0,0,w+1,FriSupport.extra n 0 H⟩

def profile (n H w : Nat) (before : Nat → Cap) (i : Nat) :=
  if i = 0 then lastCap n H w
  else if i ≤ H then foldCap n H w i
  else before (i-(H+1))

/-- Each list item incurs one bit in the serialized list length. -/
def headers (label : Bits) (ls : List Layer) :=
  (ls.map fun l => 1 + ((Serial.commit label).put l.commit).length).sum

def packets (ps : List Packet) :=
  (ps.map fun r => 1 + (Serial.packet.put r).length).sum

def charge (n : Nat) (caps : Nat → Cap) (a : Address) :=
  1 + (caps a.position).opening n a.position

def Within (n : Nat) (label : Bits) (caps : Nat → Cap) (k : Nat) (ls : List Layer) :=
  ∀ i l, ls[i]? = some l → (caps (k+i)).Fits n label l

variable {n k H : Nat} {caps : Nat → Cap} {ls : List Layer} {label : Bits}

theorem Within.cons {l : Layer} (head : (caps k).Fits n label l)
    (tail : Within n label caps (k+1) ls) : Within n label caps k (l::ls) := by
  intro i x hit
  cases i with
  | zero =>
    obtain rfl := Option.some.inj hit
    exact head
  | succ j =>
    rw [show k+(j+1) = k+1+j by omega]
    exact tail j x hit

private theorem packet_bound (fits : Within n label caps 0 ls) (p : Pick ls) :
    (Serial.packet.put p.packet).length ≤
      (caps p.position.val).opening n p.position.val := by
  have ok := fits p.position.val ls[p.position] (List.getElem?_eq_getElem p.position.isLt)
  rw [Nat.zero_add] at ok
  rw [Serial.length_packet,Cap.opening,Pick.packet]
  dsimp only
  have bound := Serial.length_path (ok.path p.index)
  have height := ok.height
  have id := ok.id
  have := Nat.mul_le_mul_right (Serial.chunkCost (3*n)) height
  omega

private theorem pick_bound (fits : Within n label caps 0 ls) (qs : List Address) :
    packets ((qs.filterMap (Address.pick ls)).map Pick.packet) ≤
      (qs.map (charge n caps)).sum := by
  induction qs with
  | nil => exact le_rfl
  | cons a qs ih =>
    rw [List.filterMap_cons,Address.pick,List.map_cons,List.sum_cons]
    by_cases lt : a.position < ls.length
    · rw [dif_pos lt]
      simp only [List.map_cons,packets,List.sum_cons]
      exact Nat.add_le_add (Nat.add_le_add_left (packet_bound fits
        ⟨⟨_,lt⟩,resize _ a.index⟩) _) ih
    · rw [dif_neg lt]
      exact ih.trans (Nat.le_add_left _ _)

private theorem overhead {α : Type} (cost : α → Nat) (xs : List α) :
    (xs.map (fun x => 1 + cost x)).sum = xs.length + (xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem bound (fits : Within n label caps 0 ls) (qs : List Address) :
    ((Serial.transcript label).put
      (finish ls (qs.filterMap (Address.pick ls)))).length ≤
        2 + headers label ls + (qs.map (charge n caps)).sum := by
  have pk := pick_bound fits qs
  rw [Serial.length_transcript,Protocol.finish,headers,overhead]
  rw [packets,overhead] at pk
  simp only [List.length_map,List.map_map,Function.comp_def] at pk ⊢
  omega

variable {f : Binary} {p : Nat}

open private nextState from ZKVM.Proof.Universal.Fri.Sent in
theorem emitted (a : Plan f n p H) (before : Nat → Cap) (j : Nat) (le : j ≤ H)
    (g : Oracle) (w : Point j → f.K) (size : ls.length + j = H+3)
    (prior : Within n label (profile n H f.width before) (j+1) ls) :
    let z := (a.emit j le ls w g).1
    Within n label (profile n H f.width before) 0 z.all ∧
    headers label z.all ≤ headers label ls + j * (1 + (foldCap n H f.width 0).header n) +
      (1 + (lastCap n H f.width).header n) := by
  induction j generalizing ls g with
  | zero =>
    let d := terminalWord f n H ls.length w
    let l := (send n ls d g).1
    have ok : (lastCap n H f.width).Fits n label l := by
      apply Cap.fits_send
      · exact size.le
      · exact le_rfl
      · exact fun _ => le_rfl
      · refine (Serial.length_compact ..).trans ?_
        exact Nat.add_le_add_right (f.write_length _).le 1
      · exact le_rfl
    refine ⟨Within.cons (k := 0) ok prior,?_⟩
    change headers label (l::ls) ≤ _
    rw [Nat.zero_mul,Nat.add_zero,Nat.add_comm (headers label ls)]
    exact Nat.add_le_add (Nat.add_le_add_left ok.commit _) le_rfl
  | succ j ih =>
    let d := draft f n H ls.length (j+1) w
    let l := send n ls d g
    have ok : (foldCap n H f.width (j+1)).Fits n label l.1 := by
      apply Cap.fits_send
      · change ls.length ≤ H+3-(j+1)
        omega
      · exact le_rfl
      · exact fun _ => (f.write_length _).le
      · exact Serial.length_compact _ []
      · exact le_rfl
    have profileOk : (profile n H f.width before (j+1)).Fits n label l.1 := by
      rw [profile,if_neg (Nat.succ_ne_zero _),if_pos le]
      exact ok
    let next := buffer ((a.domain.project j le).reduce w (read f l.1.reply))
    have step := ih (Nat.le_of_succ_le le) l.2 next
      (by rw [List.length_cons]; omega) (Within.cons profileOk prior)
    simp only [Plan.emit,Plan.emitWith.eq_2,nextState]
    dsimp only [next,l,d] at step
    refine ⟨step.1,step.2.trans ?_⟩
    have head : 1 + ((Serial.commit label).put l.1.commit).length ≤
        1 + (foldCap n H f.width 0).header n := Nat.add_le_add_left ok.commit _
    change 1 + ((Serial.commit label).put l.1.commit).length + headers label ls +
        j * (1 + (foldCap n H f.width 0).header n) + _ ≤ _
    rw [Nat.succ_mul]
    omega

end Uxn.ZK.Proof.Universal.Fri.Budget
