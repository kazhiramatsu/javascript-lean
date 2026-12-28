import ReplayBasis
import Test262ForwardArguments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "forwardArgumentsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ForwardArguments.lexAll body | throwError "unsupported forwarded arguments tokens"
  let some invocation := ForwardArguments.parse tokens | throwError "unsupported forwarded arguments"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
