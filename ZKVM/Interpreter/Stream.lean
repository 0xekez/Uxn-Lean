import Uxn.Host

namespace Uxn.ZK.Interpreter.Stream

abbrev Rom := { r : ByteArray // r.size ≤ 0xff00 }
abbrev Writes := List Host.Write
abbrev Emit (Q : Type) := Q × Writes

def feed (p : Emit Q) (f : Q → Emit R) : Emit R :=
  let r := f p.1
  (r.1, p.2 ++ r.2)

def scan (f : Q → α → Emit Q) (q : Q) : List α → Emit Q
  | [] => (q, [])
  | a :: as => feed (f q a) fun r => scan f r as

structure Reader (Q : Type) where
  boot : Rom → Bool → Emit Q
  arg : Q → UInt8 → Emit Q
  sep : Q → Bool → Emit Q

def Reader.args (d : Reader Q) (q : Q) : List String → Emit Q
  | [] => (q, [])
  | a :: as => feed (scan d.arg q a.toUTF8.data.toList) fun r =>
      feed (d.sep r as.isEmpty) fun t => d.args t as

def Reader.read (d : Reader Q) (r : Rom) (args : List String) : Emit Q :=
  feed (d.boot r (!args.isEmpty)) fun q => d.args q args

end Uxn.ZK.Interpreter.Stream
