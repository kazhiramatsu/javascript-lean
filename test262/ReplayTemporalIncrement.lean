import ReplayBasis
import Test262TemporalIncrement
import FlowTemporalIncrementFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalIncrementSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalIncrement.lexAll body | throwError "unsupported temporalIncrement token"
  let some p := TemporalIncrement.parse ts | throwError "unsupported temporalIncrement program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
