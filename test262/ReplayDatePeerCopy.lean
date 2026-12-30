import ReplayBasis
import Test262DatePeerCopy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "datePeerCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DatePeerCopy.lexAll body | throwError "unsupported cross-realm Date slot copies after prototype mutations script tokens"
  let some invocation := DatePeerCopy.parse tokens | throwError "unsupported cross-realm Date slot copies after prototype mutations script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
