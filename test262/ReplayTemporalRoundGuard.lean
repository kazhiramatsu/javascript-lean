import ReplayBasis
import Test262TemporalRoundGuard

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRoundGuardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRoundGuard.lexAll body | throwError "unsupported temporalRoundGuard token"
  let some p := TemporalRoundGuard.parse ts | throwError "unsupported temporalRoundGuard program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
