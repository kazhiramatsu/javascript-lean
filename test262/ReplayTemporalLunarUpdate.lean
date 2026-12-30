import ReplayBasis
import Test262TemporalLunarUpdate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalLunarUpdateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalLunarUpdate.lexAll body | throwError "unsupported temporalLunarUpdate token"
  let some p := TemporalLunarUpdate.parse ts | throwError "unsupported temporalLunarUpdate program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
