import Test262TemporalIntlCalendarInvocation
import Test262TemporalInfinityLex

/-!
Read the nested literal and the entire throwing callback.
The service label and constructor must agree, and the field shorthand
must reference the calendar supplied by destructuring.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIntlCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (Part Atom Bag TypeErrorInfo)
open TemporalDurationString (Stored Make allocate)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalLex (Reader take word string)
open IntrinsicOwn (Reads)
open Assign (bind_some_iff lengthKey indexKey)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (HasSlot)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

def item (service : Service) (ts : Tokens) := take [.lb,
  .str (ascii ("Intl." ++ service.name)),.comma,.word "new",.word "Intl",.dot,.word service.name,
  .lp,.str (ascii "en"),.comma,.lc,.word "calendar",.colon,.str (ascii "iso8601"),.rc,.rp,.rb,.comma] ts

def declaration (name : String) (ts : Tokens) : Option (Input × Tokens) := do
  let (x,t) ← TemporalConstruct.construct (← take [.word "const",.word name,.eq] ts)
  return (x,← take [.semi] t)

def startLoop (binding : String) := take [.word "for",.lp,.word "const",.lb,.word "name",.comma,
  .word binding,.rb,.word "of",.word "intlCalendarObjects",.rp,.lc]

def entries (xs : Bag) : Nat → Reader Bag
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.word "calendar",.rc,.semi] ts then return (xs,t)
    let (name,t) ← word ts
    let k ← TemporalTypes.part name
    guard (k ≠ .calendar ∧ (TemporalTypes.lookup k xs).isNone)
    let (value,t) ← TemporalTypes.Read.fieldValue (← take [.colon] t)
    if let .int z := value then guard (z.natAbs ≤ 2^53)
    entries ((k,value)::xs) n (← take [.comma] t)

def fields (name : String) (ts : Tokens) : Option (Bag × Tokens) := do
  entries [] 24 (← take [.word "const",.word name,.eq,.lc] (← startLoop "calendar" ts))

def assertion (ts : Tokens) : Option Tokens := do
  TemporalLex.arrow (← take [.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.lp,.rp] ts)

def finish (ts : Tokens) : Option Unit := do
  let tag := TemporalInfinity.mark "${name} instance is not accepted as a calendar"
  let [] ← take [.rp,.comma,.word tag,.rp,.semi,.rc] ts | none
  return ()

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "intlCalendarObjects",.eq,.lb] ts
  let t ← take [.rb,.semi] (← item .locale (← item .formatter t))
  if let some (x,t) := declaration "instance" t then
    let t ← assertion (← startLoop "calendarLike" t)
    finish (← take [.word "instance",.dot,.word "withCalendar",.lp,.word "calendarLike"] t)
    return ⟨.replace x,[]⟩
  if let some (x,t) := declaration "duration1" t then
    let (y,t) ← declaration "duration2" t
    let (bag,t) ← fields "relativeTo" t
    let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "compare",.lp,
      .word "duration1",.comma,.word "duration2",.comma,.lc,.word "relativeTo",.rc] (← assertion t)
    finish t
    return ⟨.compare x y,bag⟩
  if let some (x,t) := declaration "duration" t then
    let (bag,t) ← fields "relativeTo" t
    let (op,t) ← word (← take [.word "duration",.dot] (← assertion t))
    guard (op = "round" ∨ op = "total")
    let label := if op = "round" then "smallestUnit" else "unit"
    finish (← take [.lp,.lc,.word label,.colon,.str (ascii "months"),.comma,.word "relativeTo",.rc] t)
    return ⟨.rounding x (op == "total"),bag⟩
  let (bag,t) ← fields "bag" t
  let (f,t) ← TemporalLex.family (← assertion t)
  finish (← take [.dot,.word "from",.lp,.word "bag"] t)
  return ⟨.fromBag f,bag⟩

end JsProof.Test262.TemporalIntlCalendar
