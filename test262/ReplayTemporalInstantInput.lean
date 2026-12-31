import ReplayBasis
import Test262TemporalInstantInput

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalInstantInputSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalInstantInput.lexAll body | throwError "unsupported temporalInstantInput token"
  let some p := TemporalInstantInput.parse ts | throwError "unsupported temporalInstantInput program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
