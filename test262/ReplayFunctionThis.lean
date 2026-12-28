import ReplayBasis
import Test262FunctionThis

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionThisSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionThis.lexAll body | throwError "unsupported function receiver tokens"
  let some invocation := FunctionThis.parse tokens | throwError "unsupported function receiver"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
