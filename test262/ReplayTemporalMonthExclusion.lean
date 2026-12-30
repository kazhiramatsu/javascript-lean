import ReplayBasis
import Test262TemporalMonthExclusion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalMonthExclusionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalMonthExclusion.lexAll body | throwError "unsupported temporalMonthExclusion token"
  let some p := TemporalMonthExclusion.parse ts | throwError "unsupported temporalMonthExclusion program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
