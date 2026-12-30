import ReplayBasis
import Test262TemporalRelativeRound

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRelativeRoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRelativeRound.lexAll body | throwError "unsupported temporalRelativeRound token"
  let some p := TemporalRelativeRound.parse ts | throwError "unsupported temporalRelativeRound program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
