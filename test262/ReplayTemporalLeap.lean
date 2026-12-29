import ReplayBasis
import Test262TemporalLeap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalLeapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLeap.lexAll body | throwError "unsupported temporalLeap token"
  let some p := TemporalLeap.parse ts | throwError "unsupported temporalLeap program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
