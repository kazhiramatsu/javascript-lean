import Test262IntlNumericAbruptSyntax
import Test262IntlDisplayRealm
import ObjectIntlNumericAbruptDispatch

/-!
The lexer and source reader bind declarations through the last loop. The execution domain is nonempty for every supported service.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumericAbrupt
open Values Objects


open Intl.NumericAbrupt
open PromiseMethod (take)
def read (f : Family) (ts : Tokens) : Option Program := do
  let t ← take (Read.declarations f) ts
  let t ← take (Read.body (Read.site f) false) t
  let [] ← take (Read.body (Read.site f) true) t | none
  return f

def parse (ts : Tokens) : Option Program :=
  read .bigint ts <|> read .number ts <|> read .string ts

def verify (f : Program) := IntlDisplay.available f.owner

structure Passed (f : Program) : Prop where
  allocation : IntlDisplay.Instance f.owner
  count : (schedule f).length = if f = .string then 7 else 9
  effects : Visits f (schedule f) base .undef

theorem verified {f : Program} (ok : verify f = true) : Passed f :=
  ⟨IntlDisplay.instanceOf ok,by cases f <;> rfl,passed f⟩

end JsProof.Test262.IntlNumericAbrupt
