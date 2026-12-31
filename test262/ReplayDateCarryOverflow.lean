import ReplayBasis
import Test262DateCarryOverflow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "dateCarryOverflowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateCarryOverflow.lexAll body | throwError "unsupported non-finite intermediate year after normalizing months script tokens"
  let some invocation := DateCarryOverflow.parse tokens | throwError "unsupported non-finite intermediate year after normalizing months script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
