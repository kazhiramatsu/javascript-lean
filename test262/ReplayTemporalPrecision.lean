import ReplayBasis
import Test262TemporalPrecision
import FlowTemporalPrecisionFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalPrecisionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalPrecision.lexAll body | throwError "unsupported temporalPrecision token"
  let some p := TemporalPrecision.parse ts | throwError "unsupported temporalPrecision program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
