import ReplayBasis
import Test262TemporalEarlyFields

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalEarlyFieldsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalEarlyFields.lexAll body | throwError "unsupported temporalEarlyFields token"
  let some p := TemporalEarlyFields.parse ts | throwError "unsupported temporalEarlyFields program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
