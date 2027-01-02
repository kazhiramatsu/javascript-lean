import ReplayBasis
import Test262ErrorCause
import FlowErrorOptionFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "errorCause%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErrorCause.lex body | throwError "unsupported ErrorCause token"
  let some p := ErrorCause.parse ts | throwError "invalid ErrorCause test syntax"
  return Lean.toExpr (ts,p)
