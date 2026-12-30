import ReplayBasis
import Test262TemporalCalendarFallback

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarFallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarFallback.lexAll body | throwError "unsupported temporalCalendarFallback token"
  let some p := TemporalCalendarFallback.parse ts | throwError "unsupported temporalCalendarFallback program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
