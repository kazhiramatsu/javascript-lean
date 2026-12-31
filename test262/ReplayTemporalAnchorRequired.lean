import ReplayBasis
import Test262TemporalAnchorRequired

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalAnchorRequiredSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalAnchorRequired.lexAll body | throwError "unsupported temporalAnchorRequired token"
  let some p := TemporalAnchorRequired.parse ts | throwError "unsupported temporalAnchorRequired program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
