import ReplayBasis
import Test262NumberSurface

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "numberSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := NumberSurface.lexAll body | throwError "unsupported number descriptor script tokens"
  let some invocation := NumberSurface.parse tokens | throwError "unsupported number descriptor script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
