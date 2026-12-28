import Test262DescriptorView

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let .ok ts := SearchScripts.lexAll body | return "lex"
  let some p := DescriptorView.parse ts | return "syntax"
  return if DescriptorView.check .both false p then "selected" else "execution"
