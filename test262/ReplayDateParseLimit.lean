import ReplayBasis
import Test262DateParseLimit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateParseLimitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateParseLimit.lexAll body | throwError "unsupported Date parse ISO round trips and clipping script tokens"
  let some invocation := DateParseLimit.parse tokens | throwError "unsupported Date parse ISO round trips and clipping script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
