import Test262TemporalZoneBagSyntax

/-!
The grammar distinguishes shorthand fields from literal strings. A
comparison pair must use the same bound peer on opposite sides of the
two calls. Bindings in assertions are matched by name.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)
open TemporalTransfer (Endpoints Output record)

namespace Reader
open TemporalLex (take word string arrow)
open TemporalZone.Read (items expected)

def small : Tokens → Option (Nat × Tokens)
  | ⟨.js (.number x),_⟩::t => if x < 1000000 then some (x,t) else none
  | _ => none

def part (k : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← small (← take [.word k,.colon] ts)
  return (n,← take [.comma] t)

def optional (k : String) (ts : Tokens) : Option Nat × Tokens :=
  match part k ts with
  | some (n,t) => (some n,t)
  | none => (none,ts)

def bag (inlineZone : Bool) (ts : Tokens) : Option (Civil × Text × Tokens) := do
  let (y,t) ← part "year" (← take [.lc] ts)
  let (m,t) ← part "month" t
  let (day,t) ← part "day" t
  let (hour,t) := optional "hour" t
  let (minute,t) := optional "minute" t
  let t ← take [.word "timeZone"] t
  let (x,t) ← if inlineZone then string (← take [.colon] t) else some ([],t)
  return (⟨⟨y,m,day⟩,hour,minute⟩,x,← take [.rc] t)

def callee (k : Kind) (name : String) (ts : Tokens) := do
  if k.op.proto then take [.word name,.dot,.word k.op.name,.lp] ts
  else take [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word k.op.name,.lp] ts

def call (k : Kind) (name : String) (rev inlineZone : Bool) (ts : Tokens) :
    Option (Civil × Text × Tokens) := do
  let t ← callee k name ts
  let t ← if rev then take [.word name,.comma] t else some t
  let (d,x,t) ← bag inlineZone t
  let t ← if k = .compare && !rev then take [.comma,.word name] t else some t
  return (d,x,← take [.rp] t)

def tailMessage (ts : Tokens) := do
  let t ← TemporalInvalid.message 0 (← take [.comma] ts)
  take [.rp,.semi] t

def assertTrue (k : Kind) (name : String) (inlineZone : Bool) (ts : Tokens) :
    Option (Item × Text × Tokens) := do
  guard k.op.proto
  let (d,x,t) ← call k name false inlineZone (← take [.word "assert",.lp] ts)
  let t ← if k = .equal then some t else take [.dot,.word "blank"] t
  let g : Goal := if k = .equal then .equal else .blank
  return (⟨d,false,g⟩,x,← TemporalLex.endTest t)

def action (k : Kind) (name result : String) (rev : Bool) (ts : Tokens) :
    Option (Item × Tokens) := do
  if let some (block,t) := TemporalInvalid.Read.beginAssert ts then
    let (d,_,t) ← call k name rev false t
    return (⟨d,rev,.raises⟩,← TemporalInvalid.Read.endAssert block 0 t)
  if let some t := take [.word "const",.word result,.eq] ts then
    let (d,_,t) ← call k name rev false t
    let t ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word result] t
    if k = .compare then
      let t ← take [.comma,.number 0] t
      return (⟨d,rev,.zero result⟩,← tailMessage t)
    let (e,t) ← expected (← take [.dot,.word "timeZoneId",.comma] t)
    return (⟨d,rev,.label result e⟩,← tailMessage t)
  if let some (a,_,t) := assertTrue k name false ts then return (a,t)
  let (d,_,t) ← call k name rev false ts
  return (⟨d,rev,.completes⟩,← take [.semi] t)

def actions (k : Kind) (name result : String) (ts : Tokens) : Option (List Item × Tokens) := do
  if k = .compare then
    let (one,t) ← action k name "result1" false ts
    let (two,t) ← action k name "result2" true t
    return ([one,two],t)
  let (a,t) ← action k name result false ts
  return ([a],t)

end Reader

end JsProof.Test262.TemporalZoneBag
