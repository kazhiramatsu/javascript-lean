import ObjectIntlTemporalLongDayGuard
import Test262IntlDateFractionSyntax
import Test262IntlLocaleCut

/-!
Consume the options literal, callback and both returns. Retain the
unmodified Date and Temporal strings for a separate verification step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLongDay
open Values (Text Number)
open Objects


open Intl.TemporalLongDay
open Intl.Options (ascii)

open IntlDateFraction (take immediate arrow)
abbrev Tokens := Runtime.Tokens
def next := Runtime.Lex.read false
def lexAll := IntlLocaleCut.lexAll next

structure Program where
  first : Text
  fields : List String
  calls : List (Case × Text)
  deriving Repr,Lean.ToExpr

def fieldList : List String → Tokens → Option Tokens
  | [],t => take [.rb] t
  | x::xs,t => do
    let t ← take [.str (ascii x)] t
    fieldList xs (← if xs.isEmpty then some t else take [.comma] t)

def head (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "maybeGetWeekdayOnlyFormat",.lp,.rp,.lc] t
  let t ← take [.word "const",.word "fmt",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.str (ascii "en-US"),.comma,.lc,.word "weekday",.colon,.str (ascii "long"),
    .comma,.word "timeZone",.colon,.str (ascii "+00:00"),.rc,.rp,.semi] t
  let t ← take [.word "const",.word "resolvedOptions",.eq,.word "fmt",.dot,.word "resolvedOptions",
    .lp,.rp,.semi,.word "if",.lp,.lb] t
  let t ← arrow (← take [.dot,.word "some",.lp,.lp,.word "prop",.rp] (← fieldList checks t))
  let t ← take [.word "prop",.word "in",.word "resolvedOptions",.rp,.rp,.lc,.word "return"] t
  let t ← immediate [.word "null",.semi,.rc,.word "return"] t
  let t ← immediate [.word "fmt",.semi,.rc] t
  take [.word "const",.word "fmt",.eq,.word "maybeGetWeekdayOnlyFormat",.lp,.rp,.semi,
    .word "if",.lp,.word "fmt",.rp,.lc] t

def steps : List Case → Tokens → Option (List (Case × Text))
  | [],[⟨.rc,_⟩] => some []
  | [],_ => none
  | x::xs,t => do
    let ⟨.str s,_⟩::t ← take [.word "const",.word x.id,.eq,.word "Temporal",.dot,
      .word x.family.name,.dot,.word "from",.lp] t | none
    let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "fmt",
      .dot,.word "format",.lp,.word x.id,.rp,.comma,.word "expectedWeekday",.rp,.semi] t
    return (x,s)::(← steps xs t)

def parse (ts : Tokens) : Option Program := do
  let ⟨.str s,_⟩::t ← take [.word "const",.word "expectedWeekday",.eq,.word "fmt",
    .dot,.word "format",.lp,.word "new",.word "Date",.lp] (← head ts) | none
  return ⟨s,checks,← steps cases (← take [.rp,.rp,.semi] t)⟩
end JsProof.Test262.IntlTemporalLongDay
