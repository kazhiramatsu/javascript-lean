import Test262TemporalCalendarChangeProgram

/-!
Parse both calls to the same receiver, preserving the difference between
zero arguments and an explicit undefined. The helper form consumes its
field list at the arity of the named helper.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarChange
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalLex (take word arrow string)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

def missing (name : String) (explicit : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let t ← take [.word name,.dot,.word "withCalendar",.lp] (← arrow t)
  let t ← if explicit then take [.word "undefined"] t else some t
  TemporalLex.endTest (← take [.rp] t)

def admissible (name : String) := TemporalRelations.Parser.localId name &&
  !["calendar","TypeError","TemporalHelpers"].contains name

def calendar (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word "calendar"] ts then return (true,t)
  return (false,← take [.str ISO.isoId] ts)

def fields : Nat → TemporalLex.Reader (List Literal)
  | 0 => fun ts => do
    let (_,t) ← string (← take [.comma] ts)
    return ([],← take [.rp,.semi] t)
  | n+1 => fun ts => do
    let (x,t) ← TemporalConstruct.literal (← take [.comma] ts)
    let (xs,t) ← fields n t
    return (x::xs,t)

def result (receiver : String) (ts : Tokens) : Option Expected := do
  let t ← take [.word "const",.word "calendar",.eq,.str ISO.isoId,.semi,.word "const"] ts
  let (name,t) ← word t
  guard (admissible name)
  let (arg,t) ← calendar (← take [.eq,.word receiver,.dot,.word "withCalendar",.lp] t)
  let t ← take [.rp,.semi] t
  let (distinct,t) ← if let some rest := take [.word "assert",.dot,.word "notSameValue",
      .lp,.word name,.comma,.word receiver] t then
    (TemporalLex.endTest rest).map (true,·)
    else some (false,t)
  let (method,t) ← word (← take [.word "TemporalHelpers",.dot] t)
  let h ← match method with
    | "assertPlainDate" => some TemporalHelpers.Helper.date
    | "assertPlainDateTime" => some .dateTime
    | _ => none
  let (xs,t) ← fields h.arity (← take [.lp,.word name] t)
  let (byName,t) ← calendar (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word name,.dot,.word "calendarId",.comma] t)
  let [] ← TemporalLex.endTest t | none
  guard (byName == arg)
  return ⟨name,h,xs,arg,distinct⟩

def parse (ts : Tokens) : Option Program := do
  let ((false,f,d),t) ← TemporalRelations.Parser.definition ts | none
  guard (admissible d.name)
  if let some rest := missing d.name false t then
    let [] ← missing d.name true rest | none
    return ⟨f,d,none⟩
  return ⟨f,d,some (← result d.name t)⟩

end JsProof.Test262.TemporalCalendarChange
