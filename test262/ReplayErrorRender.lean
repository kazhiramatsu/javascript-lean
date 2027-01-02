import ReplayBasis
import Test262ErrorRender
import FlowErrorRenderFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "errorRender%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErrorRender.lex body | throwError "unsupported ErrorRender token"
  let some p := ErrorRender.parse ts | throwError "invalid ErrorRender test syntax"
  return Lean.toExpr (ts,p)
