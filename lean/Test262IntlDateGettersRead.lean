import Test262IntlOrderSyntax

/-!
Observe each immediate option getter, including its explicit return statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateGetters
open Values (Text Number)
open Objects


open Intl.Options.Order (Property)
open IntlOrder.Read (push properties labels field)
open PromiseMethod (take)

abbrev Tokens := Runtime.Tokens
def lexAll := IntlOrder.lexAll

structure Program where
  entries : List Property
  expected : List Text
  deriving Lean.ToExpr, Repr

def getter (ts : Tokens) : Option (Property × Tokens) := do
  let (key,t) ← field ts
  let (b,t) ← push "actual" t
  let ⟨.word "undefined",false⟩::t ← take [.word "return"] t | none
  return (⟨key,.record b⟩,← take [.semi,.rc] t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "actual",.eq,.lb,.rb,.semi,.word "const",.word "options",
    .eq,.lc] ts
  let (p,t) ← properties getter 25 t
  let (e,t) ← labels (← take [.semi,.word "const",.word "expected",.eq,.lb] t)
  let [] ← take [.semi,.word "let",.word "df",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.word "undefined",.comma,.word "options",.rp,.semi,
    .word "assert",.dot,.word "compareArray",.lp,.word "actual",.comma,.word "expected",
    .rp,.semi] t | none
  return ⟨p,e⟩
end JsProof.Test262.IntlDateGetters
