import ReplayBasis
import Test262TemporalEnd

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalEndSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalEnd.lexAll body | throwError "unsupported temporalEnd token"
  let some p := TemporalEnd.parse ts | throwError "unsupported temporalEnd program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
