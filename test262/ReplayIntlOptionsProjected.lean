import ReplayBasis
import Test262IntlOptionsProjected

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlOptionsProjectedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlOptionsProjected.lexAll body | throwError "unsupported intlOptionsProjected token"
  let some p := IntlOptionsProjected.parse ts | throwError "unsupported intlOptionsProjected script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
