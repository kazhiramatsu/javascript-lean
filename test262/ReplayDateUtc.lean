import ReplayBasis
import Test262DateUtc

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateUtcSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateUtc.lexAll body | throwError "unsupported Date.UTC arguments script tokens"
  let some invocation := DateUtc.parse tokens | throwError "unsupported Date.UTC arguments script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
