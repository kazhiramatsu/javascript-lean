import Test262TemporalDurationExcessLex

/-!
Bind the four locals and use each exactly once per polarity. Permit semicolon insertion before the loop only across a line terminator. Require the complete template and nested negated() call for subtraction.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}
open TemporalLex (take word arrow Reader)

namespace Read

def literal : Reader Nat
  | ⟨.js (.number n),_⟩::ts => some (n,ts)
  | _ => none

def binding (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← literal (← take [.word "const",.word name,.eq] ts)
  return (n,← take [.semi] t)

def factory (key : String) := take [.word "Temporal",.dot,.word "Duration",.dot,.word "from",
    .lp,.lc,.word key,.colon]

def group (negative : Bool) (ts : Tokens) : Option Tokens := do
  let sign := if negative then [Runtime.Lexeme.minus] else []
  let t ← take (sign ++ [.word "maxSec",.rc,.rp,.comma]) (← factory "seconds" ts)
  let t ← take (sign ++ [.word "maxMs",.rc,.rp,.comma]) (← factory "milliseconds" t)
  let t ← take (sign ++ [.word "maxUs",.rc,.rp,.comma]) (← factory "microseconds" t)
  take (sign ++ [.word "maxNs",.rc,.rp,.comma]) (← factory "nanoseconds" t)

def throws (ts : Tokens) : Option Tokens := do
  arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts)

def loop : Tokens → Option Bool := fun ts => do
  let t ← match ts with
    | ⟨.js .semi,_⟩::t => some t
    | ⟨_,true⟩::_ => some ts
    | _ => none
  let t ← throws (← take [.word "for",.lp,.word "let",.word "duration",.word "of",
    .word "durations",.rp,.lc] t)
  let t ← take [.lc,.word "duration",.dot] t
  if let some [] := take [.word "add",.lp,.word "duration",.rp,.semi,.rc,.rp,.semi,.rc] t then
    return false
  let ⟨.big 0,_⟩::t ← take [.word "subtract",.lp,.word "duration",.dot,.word "negated",
    .lp,.rp,.rp,.semi,.rc,.comma] t | none
  let [] ← take [.rp,.semi,.rc] t | none
  return true

def table (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "maxSec",.eq,.word "Number",.dot,
    .word "MAX_SAFE_INTEGER",.semi] ts
  let (ms,t) ← binding "maxMs" t
  let (us,t) ← binding "maxUs" t
  let (ns,t) ← binding "maxNs" t
  let t ← take [.word "const",.word "durations",.eq,.lb] t
  let t ← group true (← group false t)
  return .table (← loop (← take [.rb] t)) ⟨ms,us,ns⟩

end Read

end JsProof.Test262.TemporalDurationExcess
