import Test262TemporalZoneTypesCase

/-!
Select a call form from the binding and the first assertion. Every
later statement must use the same method, the same binding and the
same argument order specified by its diagnostic label.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalWrong.lexAll

namespace Parser
open TemporalLex (take word arrow)
open TemporalInfinity (mark)

def fixture (ts : Tokens) : Option (List Entry × Tokens) := do
  if let some t := take [.word "const",.word "instance",.eq] ts then
    let (input,t) ← TemporalConstruct.construct t
    let t ← take [.semi] t
    match input with
    | ⟨.duration,[.integer 1]⟩ => return ([.relative .round,.relative .total],t)
    | ⟨.instant,[.big 0]⟩ => return ([.instantText,.instantZoned],t)
    | ⟨.zonedDateTime,[.big 0,.text s]⟩ =>
      guard (s = ascii "UTC")
      return ([.zoned .equal,.zoned .since,.zoned .until,.replace],t)
    | ⟨.date,[.integer 2000,.integer 5,.integer 2]⟩ => return ([.date],t)
    | ⟨.dateTime,[.integer 2000,.integer 5,.integer 2]⟩ => return ([.dateTime],t)
    | _ => none
  if let some t := take [.word "const",.word "datetime",.eq] ts then
    let (⟨.zonedDateTime,[.big 0,.text s]⟩,t) ← TemporalConstruct.construct t | none
    guard (s = ascii "UTC")
    return ([.zoned .compare],← take [.semi] t)
  return ([.relative .compare,.zoned .create,.constructZoned],ts)

def bag (year : Nat) := take [.lc,.word "year",.colon,.number year,.comma,
  .word "month",.colon,.number 5,.comma,.word "day",.colon,.number 2,.comma,.word "timeZone",.rc]

def invocation (b : Entry) (later : Bool) (ts : Tokens) : Option Tokens := do
  match b with
  | .relative m => TemporalRelativeZone.Read.invocation m ts
  | .constructZoned =>
    let t ← take [.word "new",.word "Temporal",.dot,.word "ZonedDateTime",.lp] ts
    let (.big 0,t) ← TemporalConstruct.literal t | none
    take [.comma,.word "timeZone",.rp] t
  | .zoned .create =>
    let t ← take [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "from",.lp] ts
    take [.rp] (← bag 2000 t)
  | .zoned .compare =>
    let t ← take [.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "compare",.lp] ts
    if later then return ← take [.rp] (← bag 2020 (← take [.word "datetime",.comma] t))
    take [.comma,.word "datetime",.rp] (← bag 2020 t)
  | _ =>
    let t ← take [.word "instance",.dot,.word b.name,.lp] ts
    match b with
    | .zoned _ => take [.rp] (← bag 2020 t)
    | .instantText => take [.lc,.word "timeZone",.rc,.rp] t
    | _ => take [.word "timeZone",.rp] t

def assertion (b : Entry) (d later : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let t ← if d then take [.word "typeof",.word "timeZone",.same,.str (ascii "string"),.word "#choice",
    .word "RangeError",.colon,.word "TypeError"] t else take [.word "TypeError"] t
  let t ← invocation b later (← arrow (← take [.comma,.lp,.rp] t))
  let extra := if b = .zoned .compare then
      if later then " (second argument)" else " (first argument)"
    else ""
  take [.comma,.word (mark (TemporalZoneWrong.Read.message d ++ extra)),.rp,.semi] t

def table (possible : List Entry) (d : Bool) (ts : Tokens) :
    Option (Entry × List Row × Tokens) := do
  let name := if d then "primitiveTests" else "typeErrorTests"
  let t ← take [.word "const",.word name,.eq,.lb] ts
  let (xs,t) ← TemporalCalendar.Parser.rows 24 t
  let t ← take [.word "for",.lp,.word "const",.lb,.word "timeZone",.comma,.word "description",
    .rb,.word "of",.word name,.rp,.lc] t
  let (b,t) ← possible.findSome? (fun b => (assertion b d false t).map fun t => (b,t))
  let t ← if b = .zoned .compare then assertion b d true t else some t
  return (b,xs,← take [.rc] t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (sites,t) ← Parser.fixture ts
  let (b,xs,t) ← Parser.table sites true t
  let (_,ys,[]) ← Parser.table [b] false t | none
  return ⟨b,xs,ys⟩

end JsProof.Test262.TemporalZoneTypes
