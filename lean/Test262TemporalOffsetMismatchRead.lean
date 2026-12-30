import Test262TemporalOffsetMismatchCase

/-!
Bind duration operands and literal or shorthand relativeTo options.
The second call of a pair must use the same operands in the same order.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Operands)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Part)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Civil)
open TemporalOffsetTypes (Home Entry)
open Objects.Temporal.OffsetMismatch (Fields Rejected denied)
open TemporalLex (Reader word take string arrow)
open TemporalRelativeReject.Read (message)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalRound.lexAll

namespace Read

def assertion (ts : Tokens) : Option Tokens := do
  arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts)

def constText (name : String) : Reader Text := fun ts => do
  let (s,t) ← string (← take [.word "const",.word name,.eq] ts)
  return (s,← take [.semi] t)

def duration : Reader (String × Input) := fun ts => do
  let (name,t) ← word (← take [.word "const"] ts)
  let (d,t) ← TemporalConstruct.construct (← take [.eq] t)
  return ((name,d),← take [.semi] t)

def pairCall : Reader Text := fun ts => do
  let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp,
    .word "duration1",.comma,.word "duration2",.comma,.lc,.word "relativeTo",.colon] (← assertion ts)
  let (x,t) ← string t
  return (x,← message false (← take [.rc,.rp] t))

def pair (d : Input) (ts : Tokens) : Option Program := do
  let (("duration2",e),t) ← duration ts | none
  let (s,t) ← pairCall t
  let (u,[]) ← pairCall t | none
  return .pair d e s u

def exampleCall (name : String) (d : Input) (bound : Bool) : Reader Example := fun ts => do
  let (prior,t) ← if bound then do
    let (x,t) ← constText "relativeTo" ts
    pure (some x,t)
  else pure (none,ts)
  let (op,t) ← word (← take [.word name,.dot] (← assertion t))
  let (field,t) ← word (← take [.lp,.lc] t)
  let (unit,t) ← string (← take [.colon] t)
  let mode ← match op,field with
    | "round","largestUnit" => some (Mode.largest unit)
    | "round","smallestUnit" => some (.smallest unit)
    | "total","unit" => some (.total unit)
    | _,_ => none
  let t ← take [.comma,.word "relativeTo"] t
  let (x,t) ← match prior with
    | none => string (← take [.colon] t)
    | some v => some (v,t)
  return (⟨d,mode,x⟩,← message false (← take [.rc,.rp] t))

def durations (ts : Tokens) : Option Program := do
  let ((name,d),t) ← duration ts
  if name == "duration1" then return ← pair d t
  if name == "d" then
    let (a,[]) ← exampleCall name d false t | none
    return .sequence a.mode.method a none
  guard (name = "instance")
  let (a,t) ← exampleCall name d true t
  let (("instance2",e),t) ← duration t | none
  let (b,[]) ← exampleCall "instance2" e false t | none
  return .sequence a.mode.method a (some b)

end Read

end JsProof.Test262.TemporalOffsetMismatch
