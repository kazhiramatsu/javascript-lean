import ReplayBasis
import Test262IntlIntrinsic

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlIntrinsicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlIntrinsic.lexAll body | throwError "unsupported intlIntrinsic token"
  let some p := IntlIntrinsic.parse ts | throwError "unsupported intlIntrinsic script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
