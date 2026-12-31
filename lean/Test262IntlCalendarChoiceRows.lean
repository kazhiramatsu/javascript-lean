import Test262IntlCalendarChoicePlans
import Test262IntlNumeralLex
import Test262IntlTemporalStyleTokens

/-!
Decode literal option bags, locale extensions and expected fields.
Canonicalization acts only after preserving the source spelling.
Array rows are ordinary full string literals or explicit dense pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCalendarChoice
open Values (Text Number)
open Objects


open Intl.CalendarChoice
open Intl.Options (ascii)
open IntlDateFraction (Reader take arrow)
open IntlNumeral.Read (text rows comma)
open IntlTemporalStyle (msg)

abbrev Tokens := Runtime.Tokens
def next := IntlTemporalStyle.next
def lexAll := IntlLocaleCut.lexAll next

def extract (locale : Text) : Option Text := do
  let val := locale.drop 8
  guard (locale = tag val)
  return val

def pair : Reader (Text × Text) := fun ts => do
  let (x,t) ← text (← take [.lb] ts)
  let (y,t) ← text (← take [.comma] t)
  return ((x,y),← take [.rb] t)

def objectRow : Reader Entry := fun ts => do
  let (locale,t) ← text (← take [.lc,.word "locale",.colon] ts)
  let ext ← extract locale
  let (opt,t) ← text (← take [.comma,.word "calendar",.colon] t)
  let (result,t) ← text (← take [.comma,.word "resolved",.colon,.lc,.word "locale",.colon] t)
  let (system,t) ← text (← take [.comma,.word "calendar",.colon] t)
  let t ← take [.rc] (comma t)
  return (⟨⟨some ext,some opt⟩,⟨result,system⟩⟩,← take [.rc] (comma t))

def assertion (field : String) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word "resolvedOptions",.dot,.word field,
    .comma,.word "resolved",.dot,.word field,.comma,
    msg ("Resolved " ++ field ++ " for locale=${locale} with calendar=${calendar}"),.rp,.semi]

def matrix (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "tests",.eq,.lb] ts
  let (items,t) ← rows objectRow (t.length+1) t
  let t ← take [.semi,.word "for",.lp,.word "var",.lc,.word "locale",.comma,.word "calendar",.comma,
    .word "resolved",.rc,.word "of",.word "tests",.rp,.lc,.word "var",.word "dtf",.eq,
    .word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,.word "locale",.comma,.lc,
    .word "calendar",.rc,.rp,.semi,.word "var",.word "resolvedOptions",.eq,.word "dtf",.dot,
    .word "resolvedOptions",.lp,.rp,.semi] t
  let [] ← take [.rc] (← assertion "calendar" (← assertion "locale" t)) | none
  return .options items

def labelCall (v : String) : Reader Text := fun ts => do
  let t ← take [.word "const",.word v,.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en"),.comma,.lc,.word "calendar",.colon] ts
  let (x,t) ← text t
  return (x,← take [.rc,.rp,.semi] t)

def comparison (v label : String) : Reader Text := fun ts => do
  let (answer,t) ← text (← take [.word "assert",.dot,.word "sameValue",.lp,.word v,.dot,.word "resolvedOptions",.lp,.rp,.dot,
    .word "calendar",.comma] ts)
  return (answer,← take [.comma,.str (ascii label),.rp,.semi] t)

def canonicalization (ts : Tokens) : Option Program := do
  let (one,t) ← labelCall "fmt1" ts
  let (a,t) ← comparison "fmt1" "calendar ID is canonicalized (option)" t
  let (locale,t) ← text (← take [.word "const",.word "fmt2",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp] t)
  let (b,t) ← comparison "fmt1" "calendar ID is canonicalized (locale key)" (← take [.rp,.semi] t)
  let (two,t) ← labelCall "fmt3" t
  let (c,t) ← comparison "fmt3" "calendar ID is lowercased" t
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t)
  let (bad,t) ← text (← take [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,.str (ascii "en"),.comma,.lc,
    .word "calendar",.colon] t)
  let [] ← take [.rc,.rp,.comma,
    .str (ascii "calendar ID is capital dotted I is not lowercased (first argument)"),.rp,.semi] t | none
  return .alias one (← extract locale) two bad a b c
end JsProof.Test262.IntlCalendarChoice
