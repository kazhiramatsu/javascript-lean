import ReplayBasis
import Test262DateClip

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateClipSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateClip.lexAll body | throwError "unsupported Date numeric clipping script tokens"
  let some invocation := DateClip.parse tokens | throwError "unsupported Date numeric clipping script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
