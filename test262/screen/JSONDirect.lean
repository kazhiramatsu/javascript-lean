import Test262JSONDirect

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := JSONDirect.lexAll body | return "lex"
  let some p := JSONDirect.parse ts | return "syntax"
  return if JSONDirect.check p then "selected" else "execution"
