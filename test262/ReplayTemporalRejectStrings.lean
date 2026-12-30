import ReplayBasis
import Test262TemporalRejectStrings

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRejectStringsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRejectStrings.lexAll body | throwError "unsupported temporalRejectStrings token"
  let some p := TemporalRejectStrings.parse ts | throwError "unsupported temporalRejectStrings program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
