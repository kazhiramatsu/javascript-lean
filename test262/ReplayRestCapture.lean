import ReplayBasis
import Test262RestCapture

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "restCapture%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RestCapture.lex body | throwError "unsupported RestCapture token"
  let some p := RestCapture.parse ts | throwError "invalid RestCapture test syntax"
  return Lean.toExpr (ts,p)
