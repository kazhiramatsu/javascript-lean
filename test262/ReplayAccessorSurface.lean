import ReplayBasis
import FlowLinear
import JModelAccessorEdgeFile
import Test262AccessorSurface

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "accessorSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := AccessorSurface.lexAll body | throwError "unsupported accessor metadata script tokens"
  let some invocation := AccessorSurface.parse tokens | throwError "unsupported accessor metadata script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
