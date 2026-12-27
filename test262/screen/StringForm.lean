import Test262StringForm

set_option backward.match.sparseCases false
open JsProof.Test262 JsProof.Test262.StringForm

def classify (body : String) : String := Id.run do
  let .ok ts := StringForm.lexAll body | return "lex"
  let some p := StringForm.parse ts | return "syntax"
  return if StringForm.check p then "selected" else "execution"
