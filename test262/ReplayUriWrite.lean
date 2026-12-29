import ReplayBasis
import Test262UriWrite

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uriWrite%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UriWrite.lex body | throwError "unsupported UriWrite token"
  let some p := UriWrite.parse ts | throwError "invalid UriWrite test syntax"
  return Lean.toExpr (ts,p)
