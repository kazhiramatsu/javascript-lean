import ReplayBasis
import Test262TemporalPrimitiveOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalPrimitiveOptionsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalPrimitiveOptions.lexAll body | throwError "unsupported temporalPrimitiveOptions token"
  let some p := TemporalPrimitiveOptions.parse ts | throwError "unsupported temporalPrimitiveOptions program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
