import ObjectIntlCatalog
import Test262IntlNumeralLex

/-!
Consume the literal reference list independently of the proposal
table. Check both array comparisons, their order and the zero start
and absence of comparator in the copy-and-sort expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogEra
open Values Objects


open IntlNumeral.Read (rows text)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll

structure Program where
  entries : List Text
  deriving Repr, Lean.ToExpr

namespace Read
def ref := Runtime.Lexeme.word "requiredCalendars"
def result := Runtime.Lexeme.word "supportedCalendars"

def compare := take [.word "assert",.dot,.word "compareArray",.lp]

def label (ts : Tokens) : Option Tokens := do
  let ⟨.comma,_⟩::⟨.str _,_⟩::t := ts | none
  take [.rp,.semi] t
end Read

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← rows text ts.length (← take [.word "const",Read.ref,.eq,.lb] ts)
  let t ← Read.compare (← take [.semi] t)
  let t ← Read.label (← take [Read.ref,.comma,Read.ref,.dot,.word "slice",.lp,
    .number 0,.rp,.dot,.word "sort",.lp,.rp] t)
  let t ← take [.word "const",Read.result,.eq,.word "Intl",.dot,.word "supportedValuesOf",
    .lp,.str (Intl.Options.ascii "calendar"),.rp,.semi] t
  let [] ← Read.label (← take [Read.result,.comma,Read.ref] (← Read.compare t)) | none
  return ⟨xs⟩

end JsProof.Test262.IntlCatalogEra
