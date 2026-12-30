import ReplayBasis
import Test262DateYearZero

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateYearZeroSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateYearZero.lexAll body | throwError "unsupported Date negative year zero script tokens"
  let some invocation := DateYearZero.parse tokens | throwError "unsupported Date negative year zero script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
