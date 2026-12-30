import ReplayBasis
import Test262TemporalNudgeLimit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalNudgeLimitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalNudgeLimit.lexAll body | throwError "unsupported temporalNudgeLimit token"
  let some p := TemporalNudgeLimit.parse ts | throwError "unsupported temporalNudgeLimit program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
