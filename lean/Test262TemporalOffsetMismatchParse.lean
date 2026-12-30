import Test262TemporalOffsetMismatchRead

/-!
The object parser distinguishes shorthand from explicit time zones.
The two string arguments must match, as must the bag bindings. Reject
other option policies and require complete consumption of the script.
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

namespace Read

open TemporalZoneBag.Reader (part optional callee)

def object (z : Option Text) (name : String) : Reader CivilBag := fun ts => do
  let t ← take [.word "const",.word name,.eq,.lc] ts
  let (year,t) ← part "year" t
  let (month,t) ← part "month" t
  let (day,t) ← part "day" t
  let (hour,t) := optional "hour" t
  let (minute,t) := optional "minute" t
  let (delta,t) ← string (← take [.word "offset",.colon] t)
  let t ← take [.comma,.word "timeZone"] t
  let (zone,t) ← match z with
    | none => string (← take [.colon] t)
    | some v => some (v,t)
  return (⟨⟨⟨year,month,day⟩,hour,minute⟩,delta,zone⟩,← take [.rc,.semi] t)

def fromCall (arg : Runtime.Lexeme) (late : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [arg] (← callee .create "" (← assertion ts))
  let t ← if late then take [.comma,.lc,.word "offset",.colon,.str (ascii "reject"),.rc] t
           else pure t
  message false (← take [.rp] t)

def factory (z : Option Text) (ts : Tokens) : Option Program := do
  let name := if z.isSome then "properties" else "obj"
  let (obj,t) ← object z name ts
  let t ← fromCall (.word name) false t
  let t ← fromCall (.word name) true t
  if t.isEmpty then return .zoned .create obj none
  let (s,_) ← string (← callee .create "" (← assertion t))
  let t ← fromCall (.str s) false t
  let [] ← fromCall (.str s) true t | none
  return .zoned .create obj (some s)

def compare (late : Bool) (ts : Tokens) : Option Tokens := do
  let t ← callee .compare "" (← assertion ts)
  let (a,b) := if late then ("datetime","properties") else ("properties","datetime")
  message false (← take [.word a,.comma,.word b,.rp] t)

def zoned (ts : Tokens) : Option Program := do
  let some (zone,t) := constText "timeZone" ts | factory none ts
  let (name,_) ← word (← take [.word "const"] t)
  if name == "properties" then return ← factory (some zone) t
  let t ← take [.word "const",.word name,.eq,.word "new",.word "Temporal",.dot,
    .word "ZonedDateTime",.lp] t
  let ⟨.big 0,_⟩::t := t | none
  let (obj,t) ← object (some zone) "properties" (← take [.comma,.word "timeZone",.rp,.semi] t)
  if name == "datetime" then
    let [] ← compare true (← compare false t) | none
    return .zoned .compare obj none
  guard (name = "instance")
  let (op,t) ← word (← take [.word name,.dot] (← assertion t))
  let a ← match op with
    | "equals" => some TemporalZoneBag.Kind.equal
    | "until" => some .until
    | "since" => some .since
    | _ => none
  let [] ← message false (← take [.lp,.word "properties",.rp] t) | none
  return .zoned a obj none

end Read

def parse (ts : Tokens) : Option Program := Read.durations ts <|> Read.zoned ts

end JsProof.Test262.TemporalOffsetMismatch
