import ReplayBasis
import Test262UriHooks

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uriHooks%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UriHooks.lex body | throwError "unsupported UriHooks token"
  let some p := UriHooks.parse ts | throwError "invalid UriHooks test syntax"
  return Lean.toExpr (ts,p)
