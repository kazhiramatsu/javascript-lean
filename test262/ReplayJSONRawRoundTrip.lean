import ReplayBasis
import Test262JSONRawRoundTrip

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonRawRoundTripSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONRawRoundTrip.lexAll body | throwError "unsupported BigInt source and raw round trip script tokens"
  let some invocation := JSONRawRoundTrip.parse tokens | throwError "unsupported BigInt source and raw round trip script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
