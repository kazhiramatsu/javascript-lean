import Test262IntlFormatLex
import ObjectIntlBigDecimalOptions

/-!
The iterator destructures each ordinary row into its BigInt,
data-only option record and expected string. Reject Number inputs,
unknown currency fields, key substitutions and trailing statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlBigDecimal
open Values Objects


open PromiseMethod (take Reader)
open IntlNumeral.Read (rows text)
open Intl.Options (ascii)
open Intl.BigDecimal (Site Plan)
abbrev Tokens := Runtime.Tokens
def next := IntlFormat.next
def lexAll := IntlFormat.lexAll

structure Entry where
  value : Int
  settings : Plan
  expected : Text
  deriving Lean.ToExpr, Repr

structure Program where
  locale : Site
  tests : List Entry
  deriving Lean.ToExpr, Repr

def options : Reader Plan
  | ⟨.word "undefined",_⟩::t => some (.standard,t)
  | ⟨.lc,_⟩::t => do
    if let some t := take [.str (ascii "minimumFractionDigits"),.colon,.number 3,.rc] t then
      return (.zeros,t)
    let t ← take [.str (ascii "maximumSignificantDigits"),.colon,.number 4] t
    if let some t := take [.rc] t then return (.significant false,t)
    return (.significant true,← take [.comma,.str (ascii "style"),.colon,.str (ascii "percent"),.rc] t)
  | _ => none

def trial : Reader Entry := fun ts => do
  let (.big neg n,t) ← IntlFormat.literal (← take [.lb] ts) | none
  let (p,t) ← options (← take [.comma] t)
  let (expected,t) ← text (← take [.comma] t)
  let value := if neg then -(Int.ofNat n) else Int.ofNat n
  return (⟨value,p,expected⟩,← take [.rb] t)

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← rows trial 64 (← take [.word "const",.word "tests",.eq,.lb] ts)
  let (language,t) ← text (← take [.semi,.word "for",.lp,.word "const",.lb,
    .word "bigint",.comma,.word "options",.comma,.word "expected",.rb,
    .word "of",.word "tests",.rp,.lc,.word "const",.word "result",.eq,
    .word "bigint",.dot,.word "toLocaleString",.lp] t)
  let site ← [Site.us,Site.germany].find? fun l => decide (language = l.tag)
  let [] ← take [.comma,.word "options",.rp,.semi,.word "assert",.dot,
    .word "sameValue",.lp,.word "result",.comma,.word "expected",.rp,.semi,.rc] t | none
  return ⟨site,xs⟩

end JsProof.Test262.IntlBigDecimal
