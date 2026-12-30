import ReplayBasis
import Test262TemporalZonedEvents

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalZonedEventsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalZonedEvents.lexAll body | throwError "unsupported temporalZonedEvents token"
  let some p := TemporalZonedEvents.parse ts | throwError "unsupported temporalZonedEvents program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
