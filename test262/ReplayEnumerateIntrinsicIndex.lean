import ReplayBasis
import Test262EnumerateIntrinsicIndex

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "enumerateIntrinsicIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := EnumerateIntrinsicIndex.lexAll body | throwError "unsupported indexOf on intrinsic names script tokens"
  let some invocation := EnumerateIntrinsicIndex.parse tokens | throwError "unsupported indexOf on intrinsic names script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
