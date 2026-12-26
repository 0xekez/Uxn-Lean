import ZKVM.Proof.Universal.Codec.Elements

/-! The packet count may be large. Parse both lists by tail recursion
and retain one deferred path per packet. -/
namespace Uxn.ZK.Proof.Universal.Codec.Cursor

section
variable {A X : Type} {form : Serial.Form X} {expand : A → X}

private def collect (parse : Parse A) : Nat → List A → Parse (List A)
  | 0, acc, w => some (acc.reverse,w)
  | n+1, acc, w => do
    let (a,v) ← parse w
    collect parse n (a::acc) v

def many (parse : Parse A) : Parse (List A) := fun w => do
  let (n,v) ← w.unary
  collect parse n [] v

variable {parse : Parse A} (p : Reads form expand parse)
include p

private theorem collect_ok {n : Nat} {acc xs : List A} {w v : Cursor}
    (eq : collect parse n acc w = some (xs,v)) :
    ∃ ys, xs = acc.reverse ++ ys ∧ ys.length = n ∧
      w.view = (ys.map expand).flatMap form.put ++ v.view := by
  induction n generalizing w acc with
  | zero =>
    simp only [collect,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨[],(List.append_nil _).symm,rfl,rfl⟩
  | succ n ih =>
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at eq
    obtain ⟨a,u,e,b⟩ := eq
    obtain ⟨ys,rfl,len,tail⟩ := ih b
    refine ⟨a::ys,by simp,by simp [len],?_⟩
    rw [p.ok e,tail,List.map_cons,List.flatMap_cons,List.append_assoc]

private theorem collect_read (acc : List A) (xs : List X) {w : Cursor} {rest : Bits}
    (eq : w.view = xs.flatMap form.put ++ rest) :
    ∃ ys v, collect parse xs.length acc w = some (acc.reverse ++ ys,v) ∧
      ys.map expand = xs ∧ v.view = rest := by
  induction xs generalizing w acc with
  | nil => exact ⟨[],w,by simp [collect],rfl,eq⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.append_assoc] at eq
    obtain ⟨a,u,e,rfl,tail⟩ := p.read eq
    obtain ⟨ys,v,b,rfl,c⟩ := ih (a::acc) tail
    refine ⟨a::ys,v,?_,rfl,c⟩
    rw [List.length_cons,collect,e]
    simpa only [Option.bind_eq_bind,Option.bind,List.reverse_cons,List.append_assoc,List.singleton_append] using b

theorem many_reads : Reads form.many (List.map expand) (many parse) := by
  constructor
  · intro w xs v eq
    simp only [many,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at eq
    obtain ⟨n,u,e,b⟩ := eq
    obtain ⟨ys,xs_eq,len,c⟩ := collect_ok p b
    subst xs
    rw [unary_reads.ok e,c,←len]
    change Serial.Form.nat.put ys.length ++ _ =
      (Serial.Form.nat.put (ys.map expand).length ++ (ys.map expand).flatMap form.put) ++ _
    rw [List.length_map,List.append_assoc]
  · intro w xs rest eq
    change w.view = (Serial.Form.nat.put xs.length ++ xs.flatMap form.put) ++ rest at eq
    rw [List.append_assoc] at eq
    obtain ⟨n,u,e,hn,b⟩ := unary_reads.read eq
    change n = xs.length at hn
    subst n
    obtain ⟨ys,v,d,a,c⟩ := collect_read p [] xs b
    exact ⟨ys,v,by rw [many,e]; exact d,a,c⟩

end

def bundle (label : Bits) : Parse Bundle := fun w => do
  let (cs,u) ← many (commit label) w
  let (ps,v) ← many packet u
  return (⟨cs,ps⟩,v)

theorem bundle_reads (label : Bits) :
    Reads (Serial.transcript label) Bundle.expand (bundle label) := by
  constructor
  · intro w b v eq
    simp only [bundle,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨cs,u,e,ps,v,f,rfl,rfl⟩ := eq
    rw [(many_reads (commit_reads label)).ok e,(many_reads packet_reads).ok f,List.map_id]
    simp only [Serial.transcript,Bundle.expand,List.append_assoc]
  · intro w x rest eq
    rcases x with ⟨cs,ps⟩
    simp only [Serial.transcript,List.append_assoc] at eq
    obtain ⟨a,u,e,b,c⟩ := (many_reads (commit_reads label)).read eq
    obtain ⟨d,v,f,rfl,g⟩ := (many_reads packet_reads).read c
    rw [List.map_id] at b
    subst cs
    exact ⟨⟨a,d⟩,v,by rw [bundle,e]; simp [f],rfl,g⟩

end Uxn.ZK.Proof.Universal.Codec.Cursor
