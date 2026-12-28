import ReplayBasis
import Test262TemporalNow
import Test262TemporalYear
import Test262TemporalMonth

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalYearSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalYear.lexAll body | throwError "unsupported temporalYear token"
  let some p := TemporalYear.parse ts | throwError "unsupported temporalYear program"
  return Lean.toExpr (ts,p)

elab "temporalMonthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalMonth.lexAll body | throwError "unsupported temporalMonth token"
  let some p := TemporalMonth.parse ts | throwError "unsupported temporalMonth program"
  return Lean.toExpr (ts,p)

elab "temporalNowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalNow.lexAll body | throwError "unsupported temporalNow token"
  let some p := TemporalNow.parse ts | throwError "unsupported temporalNow program"
  return Lean.toExpr (ts,p)
