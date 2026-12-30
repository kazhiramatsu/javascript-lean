import ReplayBasis
import Test262IntlDateMirror

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlDateMirrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlDateMirror.lexAll body | throwError "unsupported intlDateMirror token"
  let some p := IntlDateMirror.parse ts | throwError "unsupported intlDateMirror script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
