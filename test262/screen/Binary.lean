import Test262Binary

set_option backward.match.sparseCases false
open JsProof.Test262 JsProof.Test262.BinaryScript

def classify (body : String) : String := Id.run do
  let .ok ts := BinaryScript.lexAll body | return "lex"
  let some p := BinaryScript.parse false ts | return "syntax"
  let some q := BinaryScript.parse true ts | return "syntax"
  return if BinaryScript.check false p && BinaryScript.check true q then "selected" else "execution"
