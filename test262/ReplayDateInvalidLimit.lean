import ReplayBasis
import Test262DateInvalidLimit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "dateInvalidLimitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateInvalidLimit.lexAll body | throwError "unsupported Date TimeClip limits and numeric reads script tokens"
  let some invocation := DateInvalidLimit.parse tokens | throwError "unsupported Date TimeClip limits and numeric reads script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpPastEndScan.first a,RegExpPastEndScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
