import ReplayBasis
import Test262ForwardFailure

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "forwardFailureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ForwardFailure.lexAll body | throwError "unsupported cross-realm invocation tokens"
  let some invocation := ForwardFailure.parse tokens | throwError "unsupported cross-realm invocation"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
