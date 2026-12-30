import ReplayBasis
import Test262TemporalFractionalDigits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "temporalFractionalDigitsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TemporalFractionalDigits.lexAll body | throwError "unsupported temporalFractionalDigits token"
  let some p := TemporalFractionalDigits.parse ts | throwError "unsupported temporalFractionalDigits program"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
