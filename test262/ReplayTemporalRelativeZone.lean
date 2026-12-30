import ReplayBasis
import Test262TemporalRelativeZone

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRelativeZoneSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRelativeZone.lexAll body | throwError "unsupported temporalRelativeZone token"
  let some p := TemporalRelativeZone.parse ts | throwError "unsupported temporalRelativeZone program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
