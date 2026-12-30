import ReplayBasis
import Test262TemporalDisplay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalDisplaySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalDisplay.lexAll body | throwError "unsupported temporalDisplay token"
  let some p := TemporalDisplay.parse ts | throwError "unsupported temporalDisplay program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
