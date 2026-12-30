import ReplayBasis
import Test262TemporalShiftError

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalShiftErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalShiftError.lexAll body | throwError "unsupported temporalShiftError token"
  let some p := TemporalShiftError.parse ts | throwError "unsupported temporalShiftError program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
