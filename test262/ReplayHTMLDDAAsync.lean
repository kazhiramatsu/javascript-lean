import ReplayBasis
import Test262HTMLDDAAsync

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "htmlDDAAsyncSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := HTMLDDAAsync.lexAll body | throwError "unsupported HTMLDDAAsync script tokens"
  let some invocation := HTMLDDAAsync.parse tokens | throwError "unsupported HTMLDDAAsync script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
