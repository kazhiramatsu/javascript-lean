import Test262TemporalProperty

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := JsProof.Values.Source.lexAll body | return "lex"
  let some p := TemporalMetadata.parse ts | return "syntax"
  return if TemporalMetadata.check p then "selected" else "execution"
