import ReplayBasis
import Test262BoundSurface
import FlowBoundSurfaceFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "boundSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := BoundSurface.lexAll body | throwError "unsupported bound property tokens"
  let some invocation := BoundSurface.parse tokens | throwError "unsupported bound property"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
