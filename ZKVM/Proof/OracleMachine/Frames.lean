import ZKVM.Proof.OracleMachine.Size

/-! Both kinds of digest frame share the same bit-access procedure. -/
namespace Uxn.ZK.Proof.Stream
open Compute
open private RO.Merkle.header from ZKVM.Proof.RO.NodeHash

variable {I J : Type} {e : Source I} {a : Source J} {n m : I → Nat}

theorem Counter.add (p : Counter e n) (q : Counter e m) :
    Counter e (fun i => n i+m i) :=
  ⟨p.poly.add q.poly,(p.read.append q.read).congr fun _ => (unary_add ..).symm⟩

theorem Counter.const (e : Source I) (k : Nat) : Counter e (fun _ => k) :=
  ⟨Poly.const k,Produces.const e (unary k)⟩

theorem Counter.mul (p : Counter e n) (q : Counter e m) :
    Counter e (fun i => n i*m i) := by
  obtain ⟨u,params,pn⟩ := p.params
  obtain ⟨z,sub,access,pm⟩ := params.extend q.read (by simpa using q.poly)
  exact sub.counter ((pn.pull access).mul pm)

structure Written (e : Source I) (c : I → Protocol.Commit) : Prop where
  data : Produces e (fun i => (c i).data)
  root : Produces e (fun i => (c i).root)
  extra : Counter e (fun i => (c i).extra)

variable {c : I → Protocol.Commit} {ms : I → Protocol.Prefix}

namespace Written

theorem pull (p : Written e c) {f : J → I} (l : Link e a f) :
    Written a (fun j => c (f j)) := ⟨p.data.pull l,p.root.pull l,p.extra.pull l⟩

theorem encode (p : Written e c) : Produces e (fun i => (c i).encode) :=
  (p.extra.code.append p.data.sized).append p.root.sized

theorem width (p : Written e c) (pn : Counter e n) :
    Counter e (fun i => (c i).width (n i)) :=
  pn.add (((Counter.const e 2).mul pn).add p.extra)

theorem frame (p : Written e c) (pn : Counter e n)
    (old : Produces e (fun i => Protocol.history (ms i))) :
    Produces e (fun i => Protocol.frame (n i) (c i) (ms i)) :=
  ((pn.code.append p.encode).append old).cons true

theorem extend (p : Written e c) {reply : I → Bits}
    (fresh : Produces e reply) (old : Produces e (fun i => Protocol.history (ms i))) :
    Produces e (fun i => Protocol.history (⟨c i,reply i⟩::ms i)) :=
  ((fresh.sized.append p.encode).append old).cons true

end Written

theorem Calls.request (mode : Cost.Access) (g : I → Oracle) (pn : Counter e n)
    (p : Written e c) (old : Produces e (fun i => Protocol.history (ms i))) :
    Calls e mode g (fun i => (Protocol.request (n i) (c i) (ms i) (g i)).1)
      (fun i => (Protocol.request (n i) (c i) (ms i) (g i)).2) :=
  digest mode g (p.width pn) (p.frame pn old)

theorem Calls.hash {node : I → RO.Merkle.Node}
    (mode : Cost.Access) (g : I → Oracle) (pn : Counter e n) (id : Counter e m)
    (data : Produces e (fun i => (node i).encode)) :
    Calls e mode g (fun i => (RO.Merkle.hash (n i) (m i) (node i) (g i)).1)
      (fun i => (RO.Merkle.hash (n i) (m i) (node i) (g i)).2) :=
  digest mode g pn ((((Produces.const e RO.Merkle.header).append pn.code).append id.code).append data)

end Uxn.ZK.Proof.Stream
