import ReplayBasis
import Test262IntlGroupingOptions

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlGroupingOptionsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlGroupingOptions.lexAll body | throwError "unsupported intlGroupingOptions token"
  let some p := IntlGroupingOptions.parse ts | throwError "unsupported intlGroupingOptions script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
