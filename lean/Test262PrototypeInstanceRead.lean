import Test262PrototypeInstanceRun

/-! All var, function and parameter references are checked. Only a
literal empty string introduces the accumulation loop. Assertion
diagnostics are also restricted to literal strings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.PrototypeInstance
open Values
open EnumerateOwnFlag (Query localName text endAssert)
open Assignments (ascii)
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take name word Reader)

abbrev lexAll := ProtoRealm.lexAll

def query : Reader Query
  | ⟨.word "hasOwnProperty",_⟩::t => some (.owns,t)
  | ⟨.word "propertyIsEnumerable",_⟩::t => some (.lists,t)
  | _ => none

def spell : Query → String
  | .owns => "hasOwnProperty"
  | .lists => "propertyIsEnumerable"

def root (ts : Tokens) : Option (Query × Text × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word "Object",.dot,.word "prototype",.dot] ts
  let (q,t) ← query t
  let (a,t) ← text (← take [.comma] t)
  return (q,a,← endAssert t)

def small : Reader Nat
  | ⟨.number n,_⟩::t => do
    guard (n < 9007199254740992)
    return (n,t)
  | _ => none

def field (ts : Tokens) : Option (Text × Tokens) := do
  let (k,t) ← word ts
  guard (k != "__proto__")
  return (ascii k,t)

def close (ts : Tokens) : Option Tokens :=
  match take [.semi,.rc] ts with
  | some t => some t
  | none => take [.rc] ts

structure Ready where
  source : Source
  receiver : String
  declared : List String
  q : Query
  wanted : Text

def simple (ts : Tokens) : Option (Ready × Tokens) := do
  let (ctor,t) ← localName (← take [.word "var"] ts)
  let (k,t) ← field (← take [.eq,.word "function",.lp,.rp,.lc,.word "this",.dot] t)
  let (n,t) ← small (← take [.eq] t)
  let (x,t) ← localName (← take [.semi,.word "var"] (← close t))
  guard (x != ctor)
  let (q,a,t) ← root (← take [.eq,.word "new",.word ctor,.semi] t)
  return (⟨.simple k n,x,[x,ctor],q,a⟩,t)

def replace (q : Query) (a : Text) (proto : String) (parent : Text)
    (t : Tokens) : Option (Ready × Tokens) := do
  let (v,t) ← text t
  let (ctor,t) ← localName (← take [.rc,.semi,.word "function"] t)
  let (arg,t) ← name (← take [.lp] t)
  let (k,t) ← field (← take [.rp,.lc,.word "this",.dot] t)
  let t ← close (← take [.eq,.word arg] t)
  let (x,t) ← localName (← take [.word ctor,.dot,.word "prototype",.eq,.word proto,
    .semi,.word "var"] t)
  guard (ctor != proto && x != ctor && x != proto)
  let (actual,t) ← text (← take [.eq,.word "new",.word ctor,.lp] t)
  return (⟨.replace k parent v actual,x,[x,ctor,proto],q,a⟩,← take [.rp,.semi] t)

def ready (ts : Tokens) : Option (Ready × Tokens) := do
  if let some (q,a,t) := root ts then
    let (x,t) ← localName (← take [.word "var"] t)
    let (k,t) ← field (← take [.eq,.lc] t)
    let t ← take [.colon] t
    match t with
    | ⟨.word b,_⟩::t =>
      guard (b == "true" || b == "false")
      return (⟨.literal k (b == "true"),x,[x],q,a⟩,← take [.rc,.semi] t)
    | _ => replace q a x k t
  else simple ts

def probe (r : Ready) (ts : Tokens) : Option (Probe × Tokens) := do
  let t ← take [.word "assert",.lp,.bang] ts
  let (b,t) := match take [.bang] t with
    | some t => (true,t)
    | none => (false,t)
  let (k,t) ← text (← take [.word r.receiver,.dot,.word (spell r.q),.lp] t)
  return (⟨k,b⟩,← endAssert (← take [.rp] t))

def tail (r : Ready) (ts : Tokens) : Option Tail := do
  if let some (p,[]) := probe r ts then return .again p
  let (a,t) ← localName (← take [.word "var"] ts)
  let (k,t) ← localName (← take [.eq,.str [],.semi,.word "for",.lp,.word "var"] t)
  guard (a != k && !r.declared.contains a && !r.declared.contains k)
  let t ← take [.word "in",.word r.receiver,.rp,.lc,.word a,.addEq,.word k,.semi,.rc] t
  let (q,t) ← text (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word a,.dot,.word "indexOf",.lp] t)
  let (n,t) ← small (← take [.rp,.comma] t)
  let [] ← endAssert t | none
  return .index q n

def parse (ts : Tokens) : Option Program := do
  let (r,t) ← ready ts
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word r.receiver,.dot,.word (spell r.q),.comma] t
  let (b,t) ← text t
  let (p,t) ← probe r (← endAssert t)
  return ⟨r.source,r.q,r.wanted,b,p,← tail r t⟩

end JsProof.Test262.PrototypeInstance
