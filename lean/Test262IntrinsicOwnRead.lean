import Test262IntrinsicOwnSyntax

/-!
One exact getOwnPropertyDescriptor query on a standard global or its prototype.
The right operand of each value comparison is parsed independently. An alias
for Script-level this must have a unique declaration before the query.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (init assertionEnd)

def ascii : Reader String
  | ⟨.str text,_⟩::ts => do
    guard (text.all (fun u => u < 128))
    return (String.ofList (text.map Char.ofNat),ts)
  | _ => none

def part : String → Option Part
  | "value" => some .value
  | "writable" => some .writable
  | "get" => some .getter
  | "set" => some .setter
  | "enumerable" => some .enumerable
  | "configurable" => some .configurable
  | _ => none

def bit : Reader Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def global (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← init ts
  return (x,← take [.word "this",.semi] t)

def root (alias : Option String) (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word ts
  if alias == some x || x == "this" || x == "globalThis" then return ("this",t)
  guard ((Properties.intrinsicArity x).isSome || ["Math","JSON","Reflect","Atomics"].contains x)
  return (x,t)

def query (alias : Option String) (t : Tokens) : Option (Address × Tokens) := do
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] t
  let (base,t) ← root alias t
  let (path,t) := match take [.dot,.word "prototype"] t with
    | none => ([base],t)
    | some tail => ([base,"prototype"],tail)
  let (k,t) ← ascii (← take [.comma] t)
  return (⟨path,k⟩,← take [.rp,.semi] t)

def expected (alias : Option String) (t : Tokens) : Option (Address × Tokens) := do
  let (base,t) ← root alias t
  let (path,t) := match take [.dot,.word "prototype",.dot] t with
    | none => ([base],take [.dot] t)
    | some tail => ([base,"prototype"],some tail)
  let (k,t) ← word (← t)
  return (⟨path,k⟩,t)

def field (alias : Option String) (x : String) (t : Tokens) : Option (Assertion × Tokens) := do
  let (name,t) ← word (← take [.word x,.dot] t)
  if name == "hasOwnProperty" then
    let (k,t) ← ascii (← take [.lp] t)
    let (b,t) ← bit (← take [.rp,.comma] t)
    return (.present (← part k) b,t)
  let f ← part name
  let t ← take [.comma] t
  match f with
  | .value =>
    let (addr,t) ← expected alias t
    return (.reference addr,t)
  | .setter =>
    let (v,t) ← ProxyOrigin.Read.literal t
    return (.setter v,t)
  | .getter => none
  | _ =>
    let (b,t) ← bit t
    return (.bit f b,t)

def operands (alias : Option String) (x : String) (t : Tokens) : Option (Assertion × Tokens) := do
  if let some (⟨.str expected,_⟩::tail) :=
      take [.word "typeof",.word x,.dot,.word "get",.comma] t then
    return (.getterType expected,tail)
  field alias x t

def assertions (alias : Option String) (x : String) :
    Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
    let (a,t) ← operands alias x t
    return a::(← assertions alias x n (← assertionEnd t))
end Read

def parse (ts : Tokens) : Option Program := do
  let (alias,t) := match Read.global ts with
    | some (x,t) => (some x,t)
    | none => (none,ts)
  let (x,t) ← ProxyCall.Read.init t
  guard (alias != some x)
  let (a,t) ← Read.query alias t
  return ⟨alias,x,a,← Read.assertions alias x t.length t⟩
end JsProof.Test262.IntrinsicOwn
