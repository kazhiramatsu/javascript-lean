import ReplayBasis
import Test262TemporalDisplayRound

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDisplayRoundSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDisplayRound.lexAll body | throwError "unsupported temporalDisplayRound token"
  let some p := TemporalDisplayRound.parse ts | throwError "unsupported temporalDisplayRound program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
