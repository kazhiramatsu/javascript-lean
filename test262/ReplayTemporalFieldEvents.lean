import ReplayBasis
import Test262TemporalFieldEvents

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalFieldEventsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalFieldEvents.lexAll body | throwError "unsupported temporalFieldEvents token"
  let some p := TemporalFieldEvents.parse ts | throwError "unsupported temporalFieldEvents program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
