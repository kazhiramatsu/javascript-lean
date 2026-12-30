import ReplayBasis
import Test262IntlRangeErrors

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlRangeErrorsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlRangeErrors.lexAll body | throwError "unsupported intlRangeErrors token"
  let some p := IntlRangeErrors.parse ts | throwError "unsupported intlRangeErrors script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
