import Test262StringSplit

set_option backward.match.sparseCases false
open JsProof.Test262 JsProof.Test262.StringSplit

def classify (body : String) : String := Id.run do
  let .ok ts := StringSplit.lexAll body | return "lex"
  let some p := StringSplit.parse ts | return "syntax"
  return if StringSplit.check p then "selected" else "execution"
