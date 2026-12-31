import Test262IntlTemporalZoneArguments
import Test262IntlTemporalStyleTokens

/-!
Use the lexer for exact backtick templates. Optional chaining, logical
OR and the required find predicates must all be present. Retain the
difference between 86400 milliseconds and one day.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalZone
open Values (Text Number)
open Objects


open Intl.TemporalZone
open Intl.DatePlain (Shape)
open Intl.Options (ascii)
open Intl.NumberSpan (Item Origin)
open IntlTemporalEra (Form)

open IntlDateFraction (take arrow)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def next : IntlLocaleCut.Step := fun line ch cs =>
  match ch,cs with
  | '|','|'::'='::_ => none
  | '|','|'::rest => some (.symbol (.word "||"),rest)
  | '?','.'::rest => some (.symbol (.word "?."),rest)
  | r,t => IntlTemporalStyle.next line r t

def lexAll := IntlLocaleCut.lexAll next

def helper (id key arg : String) :=
  take [.word "const",.word id,.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en-US"),.comma,.lc,.word key,.colon,.str (ascii arg),.rc,.rp]

def field := take [.word "part",.dot,.word "type",.same,.str (ascii "literal"),.both]

def control (r : Bool) (ts : Tokens) : Option Tokens := do
  let t ← helper "usDayPeriodSpace" "timeStyle" "short" ts
  let t ← if r then take [.dot,.word "formatRangeToParts",.lp,.number 0,.comma,.number 86400,.rp] t
    else take [.dot,.word "formatToParts",.lp,.number 0,.rp] t
  let t ← arrow (← take [.dot,.word "find",.lp,.lp,.word "part",.comma,.word "i",
    .comma,.word "parts",.rp] t)
  take [.word "parts",.lb,.word "i",.plus,.number 1,.rb,.dot,.word "type",.same,
    .str (ascii "dayPeriod"),.rp,.word "?.",.word "value",.word "||",.str [],.semi] (← field t)

def spanControl (ts : Tokens) : Option Tokens := do
  let t ← helper "usDateRangeSeparator" "dateStyle" "short" ts
  let t ← take [.dot,.word "formatRangeToParts",.lp,.number 1,.star,.number 86400,.star,.number 1000,
    .comma,.number 366,.star,.number 86400,.star,.number 1000,.rp] t
  let t ← arrow (← take [.dot,.word "find",.lp,.lp,.word "part",.rp] t)
  take [.word "part",.dot,.word "source",.same,.str (ascii "shared"),.rp,.dot,.word "value",.semi]
    (← field t)

def header (r : Bool) (ts : Tokens) : Option Tokens := do
  let t ← control r ts
  let t ← if r then spanControl t else some t
  take [.semi] (← helper "formatter" "timeZone" "Pacific/Apia" t)
end JsProof.Test262.IntlTemporalZone
