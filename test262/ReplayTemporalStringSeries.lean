import ReplayBasis
import Test262TemporalStringSeries

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalStringSeriesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalStringSeries.lexAll body | throwError "unsupported temporalStringSeries token"
  let some p := TemporalStringSeries.parse ts | throwError "unsupported temporalStringSeries program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
