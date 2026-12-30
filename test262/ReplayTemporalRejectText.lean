import ReplayBasis
import Test262TemporalRejectText

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalRejectTextSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalRejectText.lexAll body | throwError "unsupported temporalRejectText token"
  let some p := TemporalRejectText.parse ts | throwError "unsupported temporalRejectText program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
