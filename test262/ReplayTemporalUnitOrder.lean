import ReplayBasis
import Test262TemporalUnitOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalUnitOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalUnitOrder.lexAll body | throwError "unsupported temporalUnitOrder token"
  let some p := TemporalUnitOrder.parse ts | throwError "unsupported temporalUnitOrder program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
