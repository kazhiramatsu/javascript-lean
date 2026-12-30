import ReplayBasis
import Test262TemporalMonthType

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalMonthTypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalMonthType.lexAll body | throwError "unsupported temporalMonthType token"
  let some p := TemporalMonthType.parse ts | throwError "unsupported temporalMonthType program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
