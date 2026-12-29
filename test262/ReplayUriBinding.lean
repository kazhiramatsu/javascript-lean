import ReplayBasis
import Test262UriBinding

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uriBinding%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UriBinding.lex body | throwError "unsupported UriBinding token"
  let some p := UriBinding.parse ts | throwError "invalid UriBinding test syntax"
  return Lean.toExpr (ts,p)
