import ReplayBasis
import Test262DateSetGrid

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateSetGridSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateSetGrid.lexAll body | throwError "unsupported Date setter grid script tokens"
  let some invocation := DateSetGrid.parse tokens | throwError "unsupported Date setter grid script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
