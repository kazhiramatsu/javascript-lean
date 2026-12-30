import ReplayBasis
import Test262IntlKeyword

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlKeywordSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlKeyword.lexAll body | throwError "unsupported intlKeyword token"
  let some p := IntlKeyword.parse ts | throwError "unsupported intlKeyword script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
