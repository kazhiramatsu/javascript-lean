import ReplayBasis
import Test262BoundInvocation
import FlowBoundCalls

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "boundInvocationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := BoundInvocation.lexAll body | throwError "unsupported fresh receiver tokens"
  let some invocation := BoundInvocation.parse tokens | throwError "unsupported bound call"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
