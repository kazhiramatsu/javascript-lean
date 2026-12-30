import ReplayBasis
import Test262TemporalDisplayEvents

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDisplayEventsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDisplayEvents.lexAll body | throwError "unsupported temporalDisplayEvents token"
  let some p := TemporalDisplayEvents.parse ts | throwError "unsupported temporalDisplayEvents program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
