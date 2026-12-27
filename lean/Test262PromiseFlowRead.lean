import Test262PromiseFlowReadStop
import Test262PromiseFlowReadOrder
import Test262PromiseFlowReadUser

/-!
A successful parse covers the entire body. All clients use the synchronous, no-includes harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
def parse (ts : Tokens) : Option File :=
  Read.badClass ts <|> Read.stopped ts <|> Read.cached ts <|> Read.ordered ts <|>
  Read.swap ts <|> Read.speciesCase ts

end JsProof.Test262.PromiseFlow
