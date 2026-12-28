import ReplayBasis
import Test262NewCapture

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "newCapture%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NewCapture.lex body | throwError "unsupported NewCapture token"
  let some p := NewCapture.parse ts | throwError "invalid NewCapture test syntax"
  return Lean.toExpr (ts,p)
