import Test262CompoundName

set_option backward.match.sparseCases false
open JsProof.Test262 JsProof.Test262.CompoundName

def classify (body : String) : String := Id.run do
  let .ok ts := CompoundName.lexAll body | return "lex"
  let some p := CompoundName.parse ts | return "syntax"
  return if p.check then "selected" else "execution"
