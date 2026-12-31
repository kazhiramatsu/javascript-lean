import Test262IntlPluralPropertiesRead

/-!
All declarations, direct reads, and helper arguments are checked before
the first destructive probe. A missing field has an explicit undefined
argument in the parsed program.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberResolved
open Values Objects


open IntlPluralProperties (q firstChecks same descriptor rest)
open IntlDateFraction (take)
abbrev Tokens := IntlPluralProperties.Tokens
abbrev Words := IntlPluralProperties.Words
abbrev lexAll := IntlPluralProperties.lexAll

structure Program where
  probes : List (Text × Bool)
  deriving Repr, Lean.ToExpr

def create (name : String) : Words :=
  [.word "var",.word name,.eq,.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,.rp,
    .dot,.word "resolvedOptions",.lp,.rp,.semi]

def system : Words :=
  [.word "assert",.lp,.word "isValidNumberingSystem",.lp,.word "actual",.dot,
    .word "numberingSystem",.rp,.comma,q "Invalid numbering system: ",.plus,.word "actual",
    .dot,.word "numberingSystem",.rp,.semi]

def preset := same "style" (q "decimal") ++ same "minimumIntegerDigits" (.number 1) ++
  same "minimumFractionDigits" (.number 0) ++ same "maximumFractionDigits" (.number 3) ++
  same "useGrouping" (q "auto")

def parse (ts : Tokens) : Option Program := do
  let t ← take (create "actual" ++ create "actual2") ts
  let t ← take firstChecks t
  let t ← take system t
  let t ← take preset t
  return ⟨← rest (← take descriptor t)⟩
end JsProof.Test262.IntlNumberResolved
