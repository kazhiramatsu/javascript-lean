import ReplayBasis
import Test262TemporalMonthGrid

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalMonthGridSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalMonthGrid.lexAll body | throwError "unsupported temporalMonthGrid token"
  let some p := TemporalMonthGrid.parse ts | throwError "unsupported temporalMonthGrid program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
