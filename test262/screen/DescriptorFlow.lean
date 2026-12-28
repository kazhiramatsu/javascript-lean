import Test262DescriptorFlow

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := SearchScripts.lexAll body | return "lex"
  let some p := DescriptorFlow.parse ts | return "syntax"
  return if DescriptorFlow.check .both false p then "selected" else "execution"
