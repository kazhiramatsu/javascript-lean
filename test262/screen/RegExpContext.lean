import Test262RegExpContext

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := RegExpContext.lexAll body | return "lex"
  let some p := RegExpContext.parse ts | return "syntax"
  return if RegExpContext.check p then "selected" else "execution"
