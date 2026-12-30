import Test262IntlConversionSyntax

/-!
A single receiver and property must cover all four assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConversion
open Values Objects


def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.beginShared ts <|> Read.fresh .string ts
  let next := if p.inline then Read.fresh else Read.same
  let (second,t) ← next .value t
  let (third,t) ← next .hook t
  let (last,[]) ← next .symbol t | none
  guard (p = second ∧ p = third ∧ p = last)
  return p
end JsProof.Test262.IntlConversion
