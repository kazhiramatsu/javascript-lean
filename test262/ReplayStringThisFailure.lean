import ReplayBasis
import Test262StringThisFailure

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringThisFailureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringThisFailureScan.lexAll body | throwError "unsupported nullish String prototype script tokens"
  let some invocation := StringThisFailure.parse tokens | throwError "unsupported nullish String prototype script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringThisFailureScan.first a,StringThisFailureScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
