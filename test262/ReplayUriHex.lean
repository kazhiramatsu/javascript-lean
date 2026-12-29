import ReplayBasis
import Test262UriHex

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uriHex%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UriHex.lex body | throwError "unsupported UriHex token"
  let some p := UriHex.parse ts | throwError "invalid UriHex test syntax"
  return Lean.toExpr (ts,p)
