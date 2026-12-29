import Test262DateHintRejectRun
import Test262DateHintRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHintReject
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (natural same)
open Values (Datum Number)

abbrev lexAll := DateAppearance.lexAll

def datum : Reader Datum
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.null,t)
  | ⟨.word "true",_⟩::t => some (.flag true,t)
  | ⟨.word "false",_⟩::t => some (.flag false,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ts => do
    let (n,t) ← natural ts
    return (.number (Number.ofNat n),t)

def arg : Reader Hint := fun ts => do
  if let some t := take [.rp] ts then return (.missing,t)
  if let some t := take [.word "new",.word "String",.lp] ts then
    let (s,t) ← text t
    return (.boxed s,← take [.rp,.rp] t)
  if let some t := take [.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc] ts then
    let (s,t) ← text t
    return (.literalObject s,← take [.semi,.rc,.rc,.rp] t)
  let (x,t) ← datum ts
  return (.literal x,← take [.rp] t)

def binding (ts : Tokens) : Option (Option String × Option Nat × Tokens) := do
  let some t := take [.word "var"] ts | return (none,none,ts)
  let (x,t) ← localName t
  guard (!["Date","String","TypeError","RangeError","Symbol","undefined","eval",
    "arguments","NaN","Infinity"].contains x)
  let (n,t) ← natural (← take [.eq,.word "new",.word "Date",.lp] t)
  return (some x,some n,← take [.rp,.semi] t)

def reference (name : Option String) (ts : Tokens) : Option Tokens :=
  match name with
  | none => DateHint.inherited ts
  | some x => take [.word x,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] ts

def action (name : Option String) : Reader Call := fun ts => do
  let t ← reference name ts
  if name.isSome then
    let (a,t) ← arg (← take [.lp] t)
    return (.member a,t)
  let (x,t) ← datum (← take [.dot,.word "call",.lp] t)
  let (s,t) ← text (← take [.comma] t)
  return (.applied x s,← take [.rp] t)

def more (name : Option String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
    guard (err == "TypeError" || err == "RangeError")
    let (call,t) ← action name (← take [.comma,.word "function",.lp,.rp,.lc] t)
    let tail ← more name n (← endAssert (← take [.semi,.rc] t))
    return ⟨call,err == "TypeError"⟩::tail

def parse (ts : Tokens) : Option Program := do
  let (name,millis,t) ← binding ts
  let t ← reference name (← take [.word "typeof"] (← same t))
  let (expected,t) ← text (← take [.comma] t)
  let rows ← more name 20 (← endAssert t)
  guard (!rows.isEmpty)
  return ⟨millis,expected,rows⟩

end JsProof.Test262.DateHintReject
