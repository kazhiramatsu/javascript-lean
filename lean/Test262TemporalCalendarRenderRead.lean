import Test262TemporalCalendarRenderSyntax
import Test262TemporalInfinityLex

/-!
Read the receiver name and constructor prefix once. The last argument
is either the Gregorian identifier or a spread bound by the current
loop. Diagnostic interpolation is restricted to a bound string.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalJsonRender (Live Method)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (settings Resolved Saved Bound)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarRender (Name Show Intl display option)
open TemporalTypes (Available)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

def row (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.lb,.lb] ts
  let (n,t) ← if let some t := take [.rb] t then pure (Name.iso,t)
    else pure (Name.gregorian,← take [.str Name.gregorian.id,.rb] t)
  let (out,t) ← string (← take [.comma] t)
  if let some t := take [.rb] t then return (⟨n,out,none⟩,t)
  let (s,t) ← string (← take [.comma] t)
  return (⟨n,out,some s⟩,← take [.rb] t)

def args (spread : Bool) (rev : List Literal) : Nat → Reader (List Literal)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let last := if spread then take [.word "#spread",.word "args",.rp] ts
      else take [.str Name.gregorian.id,.rp] ts
    if let some t := last then return (rev.reverse,t)
    let (v,t) ← TemporalConstruct.literal ts
    args spread (v::rev) n (← take [.comma] t)

def beginCall (spread : Bool) (ts : Tokens) : Option (String × Family × List Literal × Tokens) := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["date","datetime","monthday","yearmonth"].contains id)
  let (f,t) ← TemporalLex.family (← take [.eq,.word "new"] t)
  let (l,t) ← args spread [] 11 (← take [.lp] t)
  return (id,f,l,← take [.semi,.word "const",.word "result",.eq,.word id,.dot] t)

def assertStart (t : Tokens) :=
  take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "result",.comma] t

def direct (ts : Tokens) : Option Program := do
  let (id,f,l,t) ← beginCall false ts
  let (out,t) ← string (← assertStart (← take [.word "toJSON",.lp] t))
  let (_,t) ← string (← take [.comma] t)
  let [] ← take [.rp,.semi] t | none
  return ⟨f,l,id,.json,⟨.gregorian,out,none⟩,none⟩

def getterCode (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "options",.eq,.lc,.word "get",.word "calendarName",
    .lp,.rp,.lc,.word "TemporalHelpers",.dot,.word "assertUnreachable",.lp] ts
  let (_,t) ← string t
  let t ← take [.rp,.semi,.word "return"] t
  let (_,t) ← string t
  take [.semi,.rc,.rc,.semi] t

def diagnostics := [
  TemporalInfinity.mark "${description} calendar for calendarName = always",
  TemporalInfinity.mark "${description} calendar for calendarName = auto",
  TemporalInfinity.mark "${description} calendar for calendarName = never",
  TemporalInfinity.mark "${description} calendar for calendarName = critical",
  TemporalInfinity.mark "default calendarName option is auto with ${description} calendar"]

def printPlan (described : Bool) (ts : Tokens) : Option Plan := do
  if !described then
    let t ← assertStart (← take [.word "toJSON",.lp,.word "options"] ts)
    let [] ← take [.word "expected",.rp,.semi,.rc] t | none
    return .ignored
  let t ← take [.word "toString",.lp,.lc,.word "calendarName",.colon] ts
  let (val,t) ← if let some t := take [.word "undefined"] t then pure (none,t)
    else do
      let (s,t) ← string t
      pure (some s,t)
  let t ← assertStart (← take [.rc] t)
  let (message,t) ← word (← take [.word "expected",.comma] t)
  guard (diagnostics.contains message)
  let [] ← take [.rp,.semi,.rc] t | none
  return .showName val

def loop (ts : Tokens) : Option Program := do
  let (x,t) ← row (← take [.word "const",.word "tests",.eq,.lb] ts)
  let (y,t) ← row (← take [.comma] t)
  let t := (take [.comma] t).getD t
  let t ← take [.rb,.semi] t
  let flag := x.description.isSome
  guard (flag = y.description.isSome)
  let t ← if flag then pure t else getterCode t
  let t ← take [.word "for",.lp,.word "const",.lb,.word "args",.comma,.word "expected"] t
  let t ← if flag then take [.comma,.word "description"] t else pure t
  let t ← take [.rb,.word "of",.word "tests",.rp,.lc] t
  let (id,f,l,t) ← beginCall true t
  return ⟨f,l,id,← printPlan flag t,x,some y⟩

def parse (ts : Tokens) := direct ts <|> loop ts

end JsProof.Test262.TemporalCalendarRender
