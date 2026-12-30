import Test262TemporalWeekFieldsLoop
import Test262TemporalInfinityLex

/-!
Read calendar names, constructor operands, the projected field, the
undefined assertion and its primitive-only template. No result is inferred
from the input path or its metadata.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalAccessor (Realm Site Live)
open TemporalCalendarMismatch (Entry Loaded Stored Made readCalendar loaded represented make
  attach canonical)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

structure Program where
  names : List Text
  body : Body
  deriving Lean.ToExpr

def calendars : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (item,t) ← string ts
    if let some t := take [.rb,.semi] t then return ([item],t)
    let (xs,t) ← calendars n (← take [.comma] t)
    return (item::xs,t)

/-- A final reference to the loop variable is mandatory, including
when every iteration would otherwise have had the same result. -/
def argumentsBefore : Nat → Reader (List Literal)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.word "calendar",.rp] ts then return ([],t)
    let (arg,t) ← TemporalConstruct.literal ts
    let (args,t) ← argumentsBefore n (← take [.comma] t)
    return (arg::args,t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "nonIsoCalendars",.eq,.lb] ts
  let (ids,t) ← calendars 33 t
  let t ← take [.word "for",.lp,.word "const",.word "calendar",.word "of",
    .word "nonIsoCalendars",.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,.word "new"] t
  let (f,t) ← TemporalLex.family t
  let (args,t) ← argumentsBefore 10 (← take [.lp] t)
  guard (TemporalFuture.calendarIndex f = some args.length)
  let (field,t) ← word (← take [.dot] t)
  let tag := TemporalInfinity.mark "${calendar} does not provide week numbers"
  let [] ← take [.comma,.word "undefined",.comma,.word tag,.rp,.semi,.rc] t | none
  return ⟨ids,⟨⟨f,field⟩,args⟩⟩

def check (p : Program) : Bool :=
  !p.names.isEmpty && decide (p.names.length ≤ Arrays.maxLength) && p.names.all (checked p.body)

end JsProof.Test262.TemporalWeekFields
