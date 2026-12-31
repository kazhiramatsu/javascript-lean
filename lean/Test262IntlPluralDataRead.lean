import ObjectIntlPluralData
import Test262IntlDateFractionSyntax
import Test262IntlResultOrderRead

/-!
All seven explicitly requested languages, the full messages, and the comparison argument order are checked from the Script. The claimed outcomes are independent inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralData
open Values Objects


open Intl.Options (ascii)
open Intl.PluralData (Locale locales)
open IntlDateFraction (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlDateFraction.lexAll

structure Row where
  locale : Locale
  expected : List Text
  deriving Repr, Lean.ToExpr

structure Interval where
  start : Nat
  stop : Nat
  expected : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | rows (xs : List Row)
  | range (x y : Interval)
  deriving Repr, Lean.ToExpr

def message (l : Locale) :=
  ascii ("pluralCategories order or contents incorrect for '" ++ l.tag ++ "' locale")

def rows : List Locale → IntlDateFraction.Reader (List Row)
  | [],ts => some ([],ts)
  | l::ls,ts => do
    let ⟨.str first,_⟩::rest ← take [.word "assert",.dot,.word "compareArray",.lp,
      .word "new",.word "Intl",.dot,.word "PluralRules",.lp,.str (ascii l.tag),.rp,
      .dot,.word "resolvedOptions",.lp,.rp,.dot,.word "pluralCategories",.comma,.lb] ts | none
    let (more,t) ← IntlResultOrder.Read.additional rest
    let (others,tail) ← rows ls (← take [.comma,.str (message l),.rp,.semi] t)
    return (⟨l,first::more⟩::others,tail)

def interval (ts : Tokens) : Option (Interval × Tokens) := do
  let ⟨.number n,_⟩::⟨.comma,_⟩::⟨.number m,_⟩::⟨.rp,_⟩::⟨.comma,_⟩::
      ⟨.str result,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::tail ← take [.word "assert",.dot,
        .word "sameValue",.lp,.word "pr",.dot,.word "selectRange",.lp] ts | none
  return (⟨n,m,result⟩,tail)

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "const",_⟩::rest =>
    let (x,t) ← interval (← take [.word "pr",.eq,.word "new",.word "Intl",.dot,
      .word "PluralRules",.lp,.str (ascii "en-US"),.rp,.semi] rest)
    let (y,[]) ← interval t | none
    return .range x y
  | _ =>
    let (data,[]) ← rows locales ts | none
    return .rows data

end JsProof.Test262.IntlPluralData
