import ReplayBasis
import Test262TemporalRoundUnits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRoundUnitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRoundUnits.lexAll body | throwError "unsupported temporalRoundUnits token"
  let some p := TemporalRoundUnits.parse ts | throwError "unsupported temporalRoundUnits program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
