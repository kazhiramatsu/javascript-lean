import ReplayBasis
import Test262BoundDispatch
import FlowBoundRelay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "boundDispatchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := BoundDispatch.lexAll body | throwError "unsupported bound dispatch script tokens"
  let some invocation := BoundDispatch.parse tokens | throwError "unsupported bound dispatch script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
