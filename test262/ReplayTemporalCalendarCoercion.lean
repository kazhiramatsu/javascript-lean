import ReplayBasis
import Test262TemporalCalendarCoercion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalCalendarCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalCalendarCoercion.lexAll body | throwError "unsupported temporalCalendarCoercion token"
  let some p := TemporalCalendarCoercion.parse ts | throwError "unsupported temporalCalendarCoercion program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
