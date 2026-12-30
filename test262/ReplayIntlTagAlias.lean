import ReplayBasis
import Test262IntlTagAlias

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlTagAliasSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlTagAlias.lexAll body | throwError "unsupported intlTagAlias token"
  let some p := IntlTagAlias.parse ts | throwError "unsupported intlTagAlias script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
