import ReplayBasis
import Test262TemporalFuture
import FlowTemporalFutureFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalFutureSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalFuture.lexAll body | throwError "unsupported temporalFuture token"
  let some p := TemporalFuture.parse ts | throwError "unsupported temporalFuture program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
