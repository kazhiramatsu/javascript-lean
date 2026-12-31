import ReplayBasis
import Test262DateInstantEdge

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "dateInstantEdgeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateInstantEdge.lexAll body | throwError "unsupported Date and Temporal Instant nanosecond boundaries script tokens"
  let some invocation := DateInstantEdge.parse tokens | throwError "unsupported Date and Temporal Instant nanosecond boundaries script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
