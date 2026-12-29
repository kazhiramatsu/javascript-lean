import Test262MathExact

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := MathExact.lexAll body | return "lex"
  let some p := MathExact.parse ts | return "syntax"
  return if MathExact.check p then "selected" else "execution"
