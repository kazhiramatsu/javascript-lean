import Test262TemporalNew

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := Arrow.lexAll body | return "lex"
  let some p := TemporalNew.parse ts | return "syntax"
  return if TemporalNew.check p then "selected" else "execution"
