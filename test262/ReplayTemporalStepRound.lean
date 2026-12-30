import ReplayBasis
import Test262TemporalStepRound

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalStepRoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalStepRound.lexAll body | throwError "unsupported temporalStepRound token"
  let some p := TemporalStepRound.parse ts | throwError "unsupported temporalStepRound program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
