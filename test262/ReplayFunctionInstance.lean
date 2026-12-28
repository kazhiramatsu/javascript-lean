import ReplayBasis
import Test262FunctionInstance

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionInstanceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionInstance.lexAll body | throwError "unsupported function instance script tokens"
  let some invocation := FunctionInstance.parse tokens | throwError "unsupported function instance script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
