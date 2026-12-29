import ReplayBasis
import Test262ThrowerIntrinsic

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "throwerIntrinsicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ThrowerIntrinsic.lexAll body | throwError "unsupported thrower intrinsic script tokens"
  let some invocation := ThrowerIntrinsic.parse tokens | throwError "unsupported thrower intrinsic script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
