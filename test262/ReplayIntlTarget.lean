import ReplayBasis
import Test262IntlTarget

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlTargetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlTarget.lexAll body | throwError "unsupported intlTarget token"
  let some p := IntlTarget.parse ts | throwError "unsupported intlTarget script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
