import ReplayBasis
import Test262TemporalBagEvents

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalBagEventsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalBagEvents.lexAll body | throwError "unsupported temporalBagEvents token"
  let some p := TemporalBagEvents.parse ts | throwError "unsupported temporalBagEvents program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
