import ReplayBasis
import Test262IntlTemporalEraDifference

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlTemporalEraSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlTemporalEra.lexAll body | throwError "unsupported intlTemporalEra token"
  let some p := IntlTemporalEra.parse ts | throwError "unsupported intlTemporalEra script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
