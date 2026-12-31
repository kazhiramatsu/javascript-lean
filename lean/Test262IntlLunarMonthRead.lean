import ObjectIntlLunarMonthRun
import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax

/-!
Extract all five table columns, check the two find callbacks and the map-join equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarMonth
open Values (Text Number)
open Objects


open Intl.Options (ascii)
open IntlDateFraction (take Reader arrow)
open JsProof.Test262.Runtime (Lexeme)

open Intl.LunarMonth (Row)
abbrev Program := Intl.LunarMonth.Program
abbrev Tokens := Runtime.Tokens

def tag := "`en-u-ca-${calendar}`"
def found := "`${calendar} calendar date should have month part`"
def typed := "`${calendar} month part value should be a string`"
def year := "`${calendar} calendar date should have year part`"
def compared := "`format() and formatToParts() should produce consistent results for ${calendar} calendar`"

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '`' then
    let s := c::cs
    IntlDateFraction.extra tag s <|> IntlDateFraction.extra found s <|>
    IntlDateFraction.extra typed s <|> IntlDateFraction.extra year s <|>
    IntlDateFraction.extra compared s
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def calendar : Reader Temporal.Civil.Metric.Lunar
  | ⟨.str s,_⟩::t =>
    if s = ascii "chinese" then some (.chinese,t)
    else if s = ascii "dangi" then some (.dangi,t)
    else if s = ascii "hebrew" then some (.hebrew,t)
    else none
  | _ => none

def amount : Reader Nat
  | ⟨.comma,_⟩::⟨.number n,_⟩::t => some (n,t)
  | _ => none

def rows : Nat → Reader Program
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← calendar (← take [.lb] t)
    let (y,t) ← amount t
    let (m,t) ← amount t
    let (d,t) ← amount t
    let ⟨.comma,_⟩::⟨.str part,_⟩::⟨.rb,_⟩::⟨.comma,_⟩::t := t | none
    let (rest,t) ← rows n t
    return (⟨c,⟨y,m,d⟩,part⟩::rest,t)

def parse (ts : Tokens) : Option Program := do
  let (rs,t) ← rows 6 (← take [.word "const",.word "tests",.eq,.lb] ts)
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word "calendar",.comma,.word "isoYear",.comma,
     .word "zeroMonth",.comma,.word "day",.comma,.word "yearPartName",.rb,.word "of",
     .word "tests",.rp,.lc,.word "const",.word "formatter",.eq,.word "new",.word "Intl",.dot,
     .word "DateTimeFormat",.lp,.word tag,.comma,.lc,.word "year",.colon,
     .str (ascii "numeric"),.comma,.word "month",.colon,.str (ascii "long"),.comma,.word "day",
     .colon,.str (ascii "numeric"),.rc,.rp,.semi,.word "const",.word "date",.eq,.word "new",
     .word "Date",.lp,.word "isoYear",.comma,.word "zeroMonth",.comma,.word "day",.rp,.semi,
     .word "const",.word "parts",.eq,.word "formatter",.dot,.word "formatToParts",.lp,
     .word "date",.rp,.semi,.word "const",.word "monthPart",.eq,.word "parts",.dot,.word "find",
     .lp,.lp,.lc,.word "type",.rc,.rp] t
  let t ← take [.word "type",.same,.str (ascii "month"),.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,
     .word "monthPart",.comma,.word "undefined",.comma,.word found,.rp,.semi,.word "assert",
     .dot,.word "sameValue",.lp,.word "typeof",.word "monthPart",.dot,.word "value",.comma,
     .str (ascii "string"),.comma,.word typed,.rp,.semi,.word "const",.word "yearPart",.eq,
     .word "parts",.dot,.word "find",.lp,.lp,.lc,.word "type",.rc,.rp] (← arrow t)
  let t ← take [.word "type",.same,.word "yearPartName",.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,
     .word "yearPart",.comma,.word "undefined",.comma,.word year,.rp,.semi,.word "const",
     .word "formatted",.eq,.word "formatter",.dot,.word "format",.lp,.word "date",.rp,.semi,
     .word "const",.word "reconstructed",.eq,.word "parts",.dot,.word "map",.lp,.lp,.word "part",
     .rp] (← arrow t)
  let [] ← take [.word "part",.dot,.word "value",.rp,.dot,.word "join",.lp,.str (ascii ""),.rp,.semi,
     .word "assert",.dot,.word "sameValue",.lp,.word "formatted",.comma,.word "reconstructed",
     .comma,.word compared,.rp,.semi,.rc] (← arrow t) | none
  return rs

def verify := Intl.LunarMonth.verify
def Passed := Intl.LunarMonth.Passed
theorem verified {p} (ok : verify p = true) : Passed p := Intl.LunarMonth.verified ok
end JsProof.Test262.IntlLunarMonth
