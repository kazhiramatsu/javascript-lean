import ReplayBasis
import Test262ObjectPreventGrowth

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "objectPreventGrowthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ObjectPreventGrowth.lexAll body | throwError "unsupported object prevent growth script tokens"
  let some invocation := ObjectPreventGrowth.parse tokens | throwError "unsupported object prevent growth script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
