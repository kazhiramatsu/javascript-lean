import ReplayBasis
import Test262TemporalTableMonthRead

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalTableMonthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalMonth.lexAll body | throwError "unsupported temporalTableMonth token"
  let some p := TemporalTable.Months.parse ts | throwError "unsupported temporalTableMonth program"
  return Lean.toExpr (ts,p)
