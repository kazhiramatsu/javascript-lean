import Test262TemporalYearSyntax

/-!
When present, the options binding is never passed as an argument.
A date has an explicit day. A year-month omits it. A zoned date-time
uses a literal UTC zone, with no option or offset capable of changing it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalYear
open Objects.Temporal Objects.Temporal.CalendarYear
namespace Parser
open TemporalLex (Reader take name word family)

def tail (k : CalendarYear.Kind) (ts : Tokens) : Option Tokens := do
  if k = .yearMonth then return ts
  let t ← take [.comma,.word "day",.colon,.number 1] ts
  if k = .date then return t
  let t ← take [.comma,.word "hour",.colon,.number 12,
      .comma,.word "minute",.colon,.number 34] t
  if k = .dateTime then return t
  let (id,t) ← name (← take [.comma,.word "timeZone",.colon] t)
  guard (id = "UTC")
  return t

def defaultClock (k : CalendarYear.Kind) (t : Tokens) : Option Tokens := do
  let a ← if k = .yearMonth then some t else take [.comma,.word "day",.colon,.number 1] t
  if k = .zoned then
    let (zone,u) ← name (← take [.comma,.word "timeZone",.colon] a)
    guard (zone = "UTC")
    return ← take [.comma,.word "calendar"] u
  take [.comma,.word "calendar"] a

def construct (compact : Bool) (ts : Tokens) : Option (CalendarYear.Kind × Tokens) := do
  let (f,t) ← family (← take [.word "const",.word "date",.eq] ts)
  let k ← ofFamily f
  let t ← take [.dot,.word "from",.lp,.lc,.word "year",.comma,.word "month",.colon,.number 1] t
  let t ← if compact then defaultClock k t else tail k (← take [.comma,.word "calendar"] t)
  return (k,← take [.rc,.rp,.semi] t)

def prop : String → Option Property
  | "daysInYear" => some .days
  | "monthsInYear" => some .months
  | "inLeapYear" => some .leap
  | _ => none

def expectation (table : Option (List Nat)) (ts : Tokens) :
    Option (Expression × Tokens) := do
  let some xs := table | do
    let (n,t) ← unsigned ts
    return (.literal n,t)
  let t ← take [.word "leapYears",.dot,.word "includes",.lp,.word "year",.rp] ts
  let some t := take [.word "#question"] t | return (.includes xs,t)
  let (a,t) ← unsigned t
  let (b,t) ← unsigned (← take [.colon] t)
  return (.branch xs a b,t)

def assertion (xs : Option (List Nat)) (ts : Tokens) : Option (Property × Expression) := do
  let (x,t) ← word (← take [.word "assert",.dot,.word "sameValue",.lp,.word "date",.dot] ts)
  let (e,t) ← expectation xs (← take [.comma] t)
  let [] ← take [.rp,.semi,.rc] t | none
  return (← prop x,e)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (c,xs,t) ← Parser.source ts
  let (start,stop,t) ← Parser.loop t
  let (k,t) ← Parser.construct c.compact t
  let (p,e) ← Parser.assertion xs t
  return ⟨c,start,stop,k,p,e⟩

end JsProof.Test262.TemporalYear
