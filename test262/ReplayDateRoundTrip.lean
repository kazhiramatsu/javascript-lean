import ReplayBasis
import Test262DateRoundTrip

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateRoundTripSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateRoundTrip.lexAll body | throwError "unsupported Date English round trip script tokens"
  let some invocation := DateRoundTrip.parse tokens | throwError "unsupported Date English round trip script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
