import ReplayBasis
import Test262FunctionConsistency

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionConsistencySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionConsistency.lexAll body | throwError "unsupported locked function properties script tokens"
  let some invocation := FunctionConsistency.parse tokens | throwError "unsupported locked function properties script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
