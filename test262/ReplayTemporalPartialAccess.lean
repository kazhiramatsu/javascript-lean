import ReplayBasis
import Test262TemporalPartialAccess

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalPartialAccessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalPartialAccess.lexAll body | throwError "unsupported temporalPartialAccess token"
  let some p := TemporalPartialAccess.parse ts | throwError "unsupported temporalPartialAccess program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
