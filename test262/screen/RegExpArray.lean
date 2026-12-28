import Test262RegExpArray

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := RegExpArray.lexAll body | return "lex"
  let some p := RegExpArray.parse ts | return "syntax"
  return if RegExpArray.check p then "selected" else "execution"
