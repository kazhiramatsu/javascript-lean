import Test262JSONStringify

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := JSONStringify.lexAll body | return "lex"
  let some p := JSONStringify.parse ts | return "syntax"
  return if JSONStringify.check p then "selected" else "execution"
