import ReplayBasis
import Test262UriSurrogates

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uriSurrogates%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UriSurrogates.lex body | throwError "unsupported UriSurrogates token"
  let some p := UriSurrogates.parse ts | throwError "invalid UriSurrogates test syntax"
  return Lean.toExpr (ts,p)
