import Test262IntlDateFractionSyntax
import Test262IntlPlainNumberLex
import ObjectIntlNumberRebuildOptions

/-!
Preserve both line-sensitive boundaries in the arrow-based reducer.
The only accepted multiline template is a fixed message containing
three identifier substitutions. No other template is a word token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberRebuild
open Values Objects


open Intl.NumberRebuild (Locale Config)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def message := "`Expected the same value for value ${value},\n     locales: ${locales} and options: ${options}`"
def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '`' then IntlDateFraction.extra message (c::cs)
  else IntlRoundInput.next line c cs

def lexAll := IntlLocaleCut.lexAll next

inductive Operand where
  | missing | first | second | literal (n : IntlPlainNumber.Literal)
  deriving Lean.ToExpr, Repr

structure Call where
  locale : Locale
  config : Config
  operand : Operand
  deriving Lean.ToExpr, Repr

structure Program where
  first : IntlPlainNumber.Literal
  second : IntlPlainNumber.Literal
  calls : List Call
  deriving Lean.ToExpr, Repr

def reducer (ts : Tokens) : Option Tokens := do
  let ⟨.word "parts",false⟩::t ← take [.word "function",.word "reduce",.lp,.word "parts",
    .rp,.lc,.word "return"] ts | none
  let t ← take [.dot,.word "map",.lp,.word "part"] t
  take [.word "part",.dot,.word "value",.rp,.dot,.word "join",.lp,.str [],.rp,.semi,.rc]
    (← IntlDateFraction.arrow t)

def wrapper : Words :=
  [.word "function",.word "compareFTPtoFormat",.lp,.word "locales",.comma,.word "options",
    .comma,.word "value",.rp,.lc,.word "const",.word "nf",.eq,.word "new",.word "Intl",
    .dot,.word "NumberFormat",.lp,.word "locales",.comma,.word "options",.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "nf",.dot,.word "format",.lp,
    .word "value",.rp,.comma,.word "reduce",.lp,.word "nf",.dot,.word "formatToParts",
    .lp,.word "value",.rp,.rp,.comma,.word message,.rp,.semi,.rc]
end JsProof.Test262.IntlNumberRebuild
