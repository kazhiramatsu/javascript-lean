import ReplayBasis
import Test262DateCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateCopy.lexAll body | throwError "unsupported Date copy script tokens"
  let some invocation := DateCopy.parse tokens | throwError "unsupported Date copy script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
