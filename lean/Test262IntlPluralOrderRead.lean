import Test262IntlDateFractionSyntax
import Test262IntlResultOrderRead

/-!
Consume the declared key array before recognizing the two fixed option loops and their independent membership oracle. Both arrow sites forbid a preceding line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralOrder
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (take arrow)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme
abbrev lexAll := IntlDateFraction.lexAll

structure Program where
  number : Bool
  declared : Intl.ResultTable.Names
  deriving Repr, Lean.ToExpr

def label := "resolvedOptions() property key order with options "

def head : Bool → Words
  | true =>
    [.word "optionsBase",.eq,.lc,.word "notation",.colon,.str (ascii "compact"),.rc,.semi,
      .word "const",.word "optionsExtensions",.eq,.lb,
      .lc,.word "style",.colon,.str (ascii "currency"),.comma,.word "currency",.colon,
      .str (ascii "XTS"),.rc,.comma,.lc,.word "style",.colon,.str (ascii "unit"),.comma,
      .word "unit",.colon,.str (ascii "percent"),.rc,.comma,.rb,.semi,
      .word "optionsExtensions",.dot,.word "forEach",.lp,.lp,.word "optionsExtension",.rp]
  | false =>
    [.word "options",.eq,.lb,.lc,.rc,.comma,.lc,.word "minimumSignificantDigits",.colon,
      .number 3,.rc,.comma,.lc,.word "minimumFractionDigits",.colon,.number 3,.rc,.comma,.rb,.semi,
      .word "options",.dot,.word "forEach",.lp,.lp,.word "option",.rp]

def assign : Words := [.word "const",.word "options",.eq,.word "Object",.dot,.word "assign",
  .lp,.lc,.rc,.comma,.word "optionsBase",.comma,.word "optionsExtension",.rp,.semi]

def body (number : Bool) : Words :=
  [.lc] ++ (if number then assign else []) ++
  [.word "const",.word "nf",.eq,.word "new",.word "Intl",.dot,
    .word (if number then "NumberFormat" else "PluralRules"),.lp,.word "undefined",.comma,
    .word (if number then "options" else "option"),.rp,.semi,
    .word "const",.word "resolved",.eq,.word "nf",.dot,.word "resolvedOptions",.lp,.rp,.semi,
    .word "const",.word "resolvedKeys",.eq,.word "Reflect",.dot,.word "ownKeys",.lp,.word "resolved",.rp,.semi,
    .word "const",.word "expectedKeys",.eq,.word "allKeys",.dot,.word "filter",.lp,.word "key"]

def ending : Words :=
  [.word "key",.word "in",.word "resolved",.rp,.semi,.word "assert",.dot,.word "compareArray",
    .lp,.word "resolvedKeys",.comma,.word "expectedKeys",.comma,.str (ascii label),.plus,
    .word "JSON",.dot,.word "stringify",.lp,.word "options",.rp,.rp,.semi,.rc,.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let ⟨.str first,_⟩::t ← take [.word "const",.word "allKeys",.eq,.lb] ts | none
  let (rest,t) ← IntlResultOrder.Read.additional t
  let t ← take [.semi,.word "const"] t
  let ⟨.word localName,_⟩::_ := t | none
  let number := decide (localName = "optionsBase")
  let t ← arrow (← take (head number) t)
  let t ← arrow (← take (body number) t)
  let [] ← take ending t | none
  return ⟨number,first::rest⟩
end JsProof.Test262.IntlPluralOrder
