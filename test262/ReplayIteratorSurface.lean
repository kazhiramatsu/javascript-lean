import ReplayBasis
import Test262IteratorSurface

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorSurface.lexAll body | throwError "unsupported iterator metadata script tokens"
  let some invocation := IteratorSurface.parse tokens | throwError "unsupported iterator metadata script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
