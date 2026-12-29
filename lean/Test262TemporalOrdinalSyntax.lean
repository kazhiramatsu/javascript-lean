import Test262TemporalMoveExecution
import ObjectTemporalFullDuration

/-!
Numeric-month receivers and the two forms of a date duration.
Only years and months may occur in the duration string, in order.
The option literal is evaluated anew inside each arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOrdinal
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

structure Input where
  params : Params
  year : Int
  month : Nat
  hour : Option Nat := none
  deriving Lean.ToExpr

def Input.fields (x : Input) : Fields :=
  { year := some x.year, month := some x.month
    day := if x.params.kind = .yearMonth then none else some 1 }

structure Program extends Input where
  sub : Bool
  period : Text
  years : Int
  deriving Lean.ToExpr

def Program.duration (p : Program) : Amount := {years := p.years}

namespace Read
open TemporalLex (arrow family name string take word endTest)
open TemporalMerge.Parser (number unsigned)

def zone (ts : Tokens) : Option Tokens := do
  let (s,t) ← name (← take [.comma,.word "timeZone",.colon] ts)
  guard (s = "UTC")
  return t

def start (ts : Tokens) : Option (Input × Tokens) := do
  let (f,t) ← family (← take [.word "const",.word "instance",.eq] ts)
  let k ← CalendarYear.ofFamily f
  let (cal,t) ← name (← take [.dot,.word "from",.lp,.lc,.word "calendar",.colon] t)
  let system ← Civil.ofName cal
  guard ([Civil.System.chinese,.dangi,.hebrew].contains system)
  let before := if k = .zoned then zone t else none
  let t := before.getD t
  let (year,t) ← number (← take [.comma,.word "year",.colon] t)
  let (month,t) ← unsigned (← take [.comma,.word "month",.colon] t)
  guard (0 < month)
  let t ← if k = .yearMonth then some t else take [.comma,.word "day",.colon,.number 1] t
  let t ← if k = .zoned ∧ before.isNone then zone t else some t
  let (hour,t) ← if let some u := take [.comma,.word "hour",.colon] t then do
    guard (k = .zoned ∨ k = .dateTime)
    let (h,t) ← unsigned u
    guard (h < 24)
    pure (some h,t)
  else some (none,t)
  return (⟨⟨system,k⟩,year,month,hour⟩,← take [.rc,.rp,.semi] t)

def opening (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let (m,t) ← word (← take [.word "instance",.dot] (← arrow t))
  let sub := m == "subtract"
  guard (m = TemporalBoundary.Parser.method sub)
  return (sub,← take [.lp] t)

def closing (ts : Tokens) : Option Tokens := do
  let (opt,t) ← name (← take [.comma,.lc,.word "overflow",.colon] ts)
  guard (opt = "reject")
  endTest (← take [.rc,.rp] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← Read.start ts
  let (sub,t) ← Read.opening t
  let (period,t) ← TemporalLex.string t
  let t ← Read.closing t
  let (years,t) ← TemporalMerge.Parser.number (← TemporalLex.take
    [.word "const",.word "oneYear",.eq,.word "new",.word "Temporal",.dot,.word "Duration",.lp] t)
  let (other,t) ← Read.opening (← TemporalLex.take [.rp,.semi] t)
  guard (sub = other)
  let [] ← Read.closing (← TemporalLex.take [.word "oneYear"] t) | none
  return ⟨x,sub,period,years⟩

end JsProof.Test262.TemporalOrdinal
