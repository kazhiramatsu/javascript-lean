import ReplayBasis
import Test262TemporalConstructorEvents

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalConstructorEventsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalConstructorEvents.lexAll body | throwError "unsupported temporalConstructorEvents token"
  let some p := TemporalConstructorEvents.parse ts | throwError "unsupported temporalConstructorEvents program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
