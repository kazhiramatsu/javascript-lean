import Test262IntlLunarCompareSyntax
import ObjectIntlLunarCompareTrace

/-!
Both loops have fixed order and closed input records. Preserve bounds
and calendar names as data for verification, and reject a line break after
return. The leap month branch consumes parseInt, never unary plus twice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarCompare
open Values (Text Number)
open Objects


open Intl.Options (ascii)
open IntlDateFraction (take Reader arrow)
open JsProof.Test262.Runtime (Lexeme)

open Temporal.Civil (System)

def leapCases (ts : Tokens) : Option Tokens := do
  let t ← take [.word "let",.word "monthCode",.semi,.word "if",.lp,.word "Number",.dot,.word "isInteger",.lp,
     .word "month",.rp,.rp,.lc,.word "monthCode",.eq,.word regular,.semi,.rc,.word "else",
     .word "if",.lp,.word "date",.dot,.word "calendarId",.same,.str (ascii "hebrew"),.rp,.lc,
     .word "monthCode",.eq,.word "hebrewMonthCodes",.lb,.word "monthPart",.dot,.word "value",.rb,
     .semi,.rc,.word "else",.lc] ts
  take [.word "const",.word "monthNumberPart",.eq,.word "Number",.dot,.word "parseInt",.lp,
     .word "monthPart",.dot,.word "value",.rp,.semi,.word "assert",.lp,.word "Number",.dot,
     .word "isInteger",.lp,.word "monthNumberPart",.rp,.comma,.word parseMonth,.rp,.semi,
     .word "monthCode",.eq,.word leap,.semi,.rc] t

def helper (l : Bool) (ts : Tokens) : Option Tokens := do
  let t ← fields l ts
  let t ← if l then do
    let t ← take [.word "const",.word "day",.eq,.plus,.word "dayPart",.dot,.word "value",.semi,.word "const",
     .word "month",.eq,.plus,.word "monthPart",.dot,.word "value",.semi] t
    leapCases t
  else take [.word "const",.word "month",.eq,.plus,.word "monthPart",.dot,.word "value",.semi,.word "const",
     .word "day",.eq,.plus,.word "dayPart",.dot,.word "value",.semi] t
  let t ← take [.word "assert",.lp,.word "Number",.dot,.word "isInteger",.lp,.word "year",.rp,.comma,
     .word numYear,.rp,.semi] t
  let t ← if l then some t else
    take [.word "assert",.lp,.word "Number",.dot,.word "isInteger",.lp,.word "month",.rp,.comma,
     .word numMonth,.rp,.semi] t
  let t ← take [.word "assert",.lp,.word "Number",.dot,.word "isInteger",.lp,.word "day",.rp,.comma,
     .word numDay,.rp,.semi,.word "return"] t
  IntlDateFraction.immediate [.lc,.word "year",.comma,.word (if l then "monthCode" else "month"),
    .comma,.word "day",.rc,.semi,.rc] t

def listName (l : Bool) := if l then "lunisolarCalendars" else "nonLunisolarCalendars"

def parseName (l : Bool) (t : Text) :=
  (Intl.LunarCompare.roster l).find? fun s => decide (t = ascii s.name)

def calendars (l : Bool) : Nat → Reader (List System)
  | 0,_ => none
  | _+1,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,⟨.str text,_⟩::⟨.comma,_⟩::ts => do
    let c ← parseName l text
    let (cs,rest) ← calendars l n ts
    return (c::cs,rest)
  | _,_ => none

def setup (l : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.semi,.word "for",.lp,.word "let",.word "calendar",.word "of",
      .word (listName l),.rp,.lc] ts
  take [.word "const",.word "dtf",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
     .str (ascii "en"),.comma,.lc,.word "calendar",.comma,.word "timeZone",.colon,
     .str (ascii "UTC"),.comma,.word "year",.colon,.str (ascii "numeric"),.comma,.word "month",
     .colon,.str (ascii "numeric"),.comma,.word "day",.colon,.str (ascii "numeric"),.comma,.rc,
     .rp,.semi,.word "for",.lp,.word "let",.word "isoYear",.eq] t

def row (l : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.semi,.word "--",.word "isoYear",.rp,.lc,.word "const",.lc,.word "year"] ts
  let t ← if l then take [.comma,.word "monthsInYear"] t else some t
  let t ← take [.rc,.eq,.word "new",.word "Temporal",.dot,.word "PlainDate",.lp,.word "isoYear",.comma,
     .number 1,.comma,.number 1,.comma,.word "calendar",.rp,.semi,.word "for",.lp,.word "let",
     .word "month",.eq,.number 1,.semi,.word "month",.word "<="] t
  let t ← take [if l then .word "monthsInYear" else .number 12] t
  take [.semi,.word "++",.word "month",.rp,.lc,.word "const",.word "date",.eq,.word "Temporal",.dot,
     .word "PlainDate",.dot,.word "from",.lp,.lc,.word "calendar",.comma,.word "year",.comma,
     .word "month",.comma,.word "day",.colon,.word "maximumDaysPerMonth",.rc,.rp,.semi,
     .word "const",.word "fields",.eq] t

def compare (l : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [helperName l,.lp,.word "dtf",.comma,.word "date",.rp,.semi] ts
  let t ← if l then
    take [.word "assert",.dot,.word "sameValue",.lp,.word "fields",.dot,.word "year",.comma,.word "date",
     .dot,.word "year",.comma,.word msgYear,.rp,.semi,.word "assert",.dot,.word "sameValue",
     .lp,.word "fields",.dot,.word "monthCode",.comma,.word "date",.dot,.word "monthCode",.comma,
     .word msgMonthCode,.rp,.semi] t
  else take [.word "const",.word "expectedYear",.eq,.word "date",.dot,.word "eraYear",.word "??",
     .word "date",.dot,.word "year",.semi,.word "assert",.dot,.word "sameValue",.lp,
     .word "fields",.dot,.word "year",.comma,.word "expectedYear",.comma,.word msgYear,.rp,
     .semi,.word "assert",.dot,.word "sameValue",.lp,.word "fields",.dot,.word "month",.comma,
     .word "date",.dot,.word "month",.comma,.word msgMonth,.rp,.semi] t
  take [.word "assert",.dot,.word "sameValue",.lp,.word "fields",.dot,.word "day",.comma,.word "date",
     .dot,.word "day",.comma,.word msgDay,.rp,.semi,.rc,.rc,.rc] t

def parse (ts : Tokens) : Option Program := do
  let (l,t) ← match ts with
    | ⟨.word "const",_⟩::_ => do some (true,← take names ts)
    | _ => some (false,ts)
  let t ← helper l t
  let (maxDay,t) ← number (← take [.word "const",.word "maximumDaysPerMonth",.eq] t)
  let (cs,t) ← calendars l 13 (← take [.semi,.word "const",.word (listName l),.eq,.lb] t)
  let (first,t) ← number (← setup l t)
  let (last,t) ← number (← take [.semi,.word "isoYear",.word ">="] t)
  let [] ← compare l (← row l t) | none
  return ⟨l,maxDay,cs,first,last⟩
end JsProof.Test262.IntlLunarCompare
