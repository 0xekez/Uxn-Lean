import ZKVM.Proof.Universal.Codec.Path

/-! Decode a commitment or a packet directly from the byte array.
Noncanonical tags in compacted public fields are rejected locally. -/
namespace Uxn.ZK.Proof.Universal.Codec.Cursor
open Protocol

def commit (label : Bits) : Parse Commit := fun w => do
  let (extra,u) ← w.unary
  let (field,u) ← u.data
  let (root,v) ← u.data
  let x := Serial.expand label field
  if Serial.compact label x == field then return (⟨x,root,extra⟩,v)
  else none

theorem commit_reads (label : Bits) : Reads (Serial.commit label) id (commit label) := by
  constructor
  · intro w a v eq
    simp only [commit,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at eq
    obtain ⟨n,u,nat,d,t,dat,r,s,root,tag⟩ := eq
    split at tag
    · next ok =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj tag)
      rw [unary_reads.ok nat,data_reads.ok dat,data_reads.ok root]
      simp only [Serial.commit,id_eq,beq_iff_eq.mp ok,List.append_assoc]
    · contradiction
  · intro w x rest eq
    simp only [Serial.commit,List.append_assoc] at eq
    obtain ⟨_,u,a,rfl,b⟩ := unary_reads.read eq
    obtain ⟨_,t,c,rfl,d⟩ := data_reads.read b
    obtain ⟨_,v,e,rfl,f⟩ := data_reads.read d
    exact ⟨x,v,by simp [commit,a,c,e,Serial.expand_compact],rfl,f⟩

def packet : Parse Pkt := fun w => do
  let (pos,w) ← w.unary
  let (tree,w) ← w.unary
  let (h,w) ← w.unary
  let (i,w) ← index h w
  let (p,w) ← path h w
  return (⟨⟨pos,h,tree,i⟩,p⟩,w)

theorem packet_reads : Reads Serial.packet Pkt.expand packet := by
  constructor
  · intro w a v eq
    simp only [packet,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨pos,w₁,a,tree,w₂,b,h,w₃,c,i,w₄,d,p,u,e,rfl,rfl⟩ := eq
    rw [unary_reads.ok a,unary_reads.ok b,unary_reads.ok c,(index_reads h).ok d,
      (path_reads h).ok e]
    simp only [Serial.packet,Pkt.expand,id_eq,List.append_assoc]
  · intro w x rest eq
    rcases x with ⟨⟨pos,h,tree,i⟩,p⟩
    simp only [Serial.packet,List.append_assoc] at eq
    obtain ⟨pos,w₁,a,rfl,e⟩ := unary_reads.read eq
    obtain ⟨tree,w₂,b,rfl,e⟩ := unary_reads.read e
    obtain ⟨h,w₃,c,rfl,e⟩ := unary_reads.read e
    obtain ⟨i,w₄,d,rfl,e⟩ := (index_reads h).read e
    obtain ⟨path,v,f,rfl,rest⟩ := (path_reads h).read e
    exact ⟨⟨⟨pos,h,tree,i⟩,path⟩,v,by simp [packet,a,b,c,d,f],rfl,rest⟩

end Uxn.ZK.Proof.Universal.Codec.Cursor
