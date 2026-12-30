import Test262IntlDateFractionSyntax
import ObjectIntlOptions

/-!
Read the two distinct resolutions, their direct field comparisons, the default-language predicate and every verifyProperty call in order. Expected descriptor presence remains explicit in the parsed program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralProperties
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (take)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme
abbrev lexAll := IntlDateFraction.lexAll

structure Program where
  probes : List (Text × Bool)
  deriving Repr, Lean.ToExpr

def q (s : String) := Runtime.Lexeme.str (ascii s)

def create (name : String) : Words :=
  [.word "var",.word name,.eq,.word "new",.word "Intl",.dot,.word "PluralRules",.lp,.rp,
    .dot,.word "resolvedOptions",.lp,.rp,.semi]

def firstChecks : Words :=
  [.word "assert",.dot,.word "notSameValue",.lp,.word "actual2",.comma,.word "actual",.comma,
    q "resolvedOptions returned the same object twice.",.rp,.semi,
    .word "assert",.lp,.word "isCanonicalizedStructurallyValidLanguageTag",.lp,
    .word "actual",.dot,.word "locale",.rp,.comma,q "Invalid locale: ",.plus,.word "actual",
    .dot,.word "locale",.rp,.semi]

def same (key : String) (value : Runtime.Lexeme) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,.word "actual",.dot,.word key,.comma,value,.rp,.semi]

def preset := same "type" (q "cardinal") ++ same "notation" (q "standard") ++
  same "minimumIntegerDigits" (.number 1) ++ same "minimumFractionDigits" (.number 0) ++
  same "maximumFractionDigits" (.number 3)

def descriptor : Words :=
  [.word "var",.word "dataPropertyDesc",.eq,.lc,.word "writable",.colon,.word "true",.comma,
    .word "enumerable",.colon,.word "true",.comma,.word "configurable",.colon,.word "true",.rc,.semi]

def rest : Tokens → Option (List (Text × Bool))
  | [] => some []
  | ⟨.word "verifyProperty",_⟩::⟨.lp,_⟩::⟨.word "actual",_⟩::⟨.comma,_⟩::⟨.str key,_⟩::
      ⟨.comma,_⟩::⟨.word value,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::t => do
    guard (value = "dataPropertyDesc" ∨ value = "undefined")
    return (key,decide (value = "dataPropertyDesc"))::(← rest t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let t ← take (create "actual" ++ create "actual2") ts
  let t ← take firstChecks t
  let t ← take preset t
  return ⟨← rest (← take descriptor t)⟩
end JsProof.Test262.IntlPluralProperties
