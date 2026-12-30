import ReplayBasis
import Test262TemporalWeekFields

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalWeekFieldsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalWeekFields.lexAll body | throwError "unsupported temporalWeekFields token"
  let some p := TemporalWeekFields.parse ts | throwError "unsupported temporalWeekFields program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
