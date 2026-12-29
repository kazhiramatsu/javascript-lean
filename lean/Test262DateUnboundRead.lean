import Test262DateUnboundRun
import Test262DateHintRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateUnbound
open Objects
open JsProof.Test262.Runtime (Tokens)
open GeneratorMeta (key)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName text endAssert)

abbrev lexAll := DateAppearance.lexAll

def safe (x : String) := !["this","arguments","eval","globalThis","Date","Symbol","String",
  "Test262Error","TypeError","RangeError","toString","valueOf","toISOString"].contains x

def item : Reader Key := fun ts => do
  if let some t := take [.word "Symbol",.dot,.word "toPrimitive"] ts then
    return (.symbol DateHintRealm.symbol,t)
  let (s,t) ← text ts
  let k := Key.string s
  guard ([key "toString",key "valueOf",key "toISOString"].contains k)
  return (k,t)

def items : Nat → Reader (List Key)
  | 0,_ => none
  | n+1,ts => do
    let (k,t) ← item ts
    if let some t := take [.rb] t then return ([k],t)
    let (ks,t) ← items n (← take [.comma] t)
    guard (!ks.contains k)
    return (k::ks,t)

def callbackBody (ts : Tokens) : Option Tokens := do
  let (x,t) ← localName (← take [.dot,.word "forEach",.lp,.word "function",.lp] ts)
  guard (safe x)
  let t ← take [.rp,.lc,.word "Object",.dot,.word "defineProperty",.lp,.word "this",
    .comma,.word x,.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,.word "throw"] t
  let ⟨.word "new",false⟩::t := t | none
  let t ← take [.word "Test262Error",.lp] t
  let t ← if let some rest := take [.word "String",.lp,.word x,.rp] t then
    some rest else take [.word x] t
  let (_,t) ← text (← take [.plus] t)
  let t ← take [.rp,.semi,.rc] t
  let t := (take [.comma] t).getD t
  take [.rc,.rp,.semi,.rc,.comma,.word "this",.rp,.semi] t

def member : Reader DateJSONRealm.Method := fun ts => do
  if let some t := DateHint.inherited ts then return (.hint,t)
  return (.json,← take [.word "Date",.dot,.word "prototype",.dot,.word "toJSON"] ts)

def parse (ts : Tokens) : Option Program := do
  let (ks,t) ← items 4 (← take [.lb] ts)
  let (x,t) ← localName (← take [.word "var"] (← callbackBody t))
  guard (safe x)
  let (m,t) ← member (← take [.eq] t)
  let (err,t) ← word (← take [.semi,.word "assert",.dot,.word "throws",.lp] t)
  guard (err == "TypeError" || err == "RangeError")
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word x,.lp] t
  let (hint,t) := match text t with
    | some (s,t) => (some s,t)
    | none => (none,t)
  let [] ← endAssert (← take [.rp,.semi,.rc] t) | none
  return ⟨ks,key x,m,hint,err == "TypeError"⟩

end JsProof.Test262.DateUnbound
