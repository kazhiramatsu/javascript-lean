import ReplayBasis
import Test262TemporalDisplayCoercion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDisplayCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDisplayCoercion.lexAll body | throwError "unsupported temporalDisplayCoercion token"
  let some p := TemporalDisplayCoercion.parse ts | throwError "unsupported temporalDisplayCoercion program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
