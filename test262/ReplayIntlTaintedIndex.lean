import ReplayBasis
import Test262IntlTaintedIndex

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "intlTaintedIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IntlTaintedIndex.lexAll body | throwError "unsupported intlTaintedIndex token"
  let some p := IntlTaintedIndex.parse ts | throwError "unsupported intlTaintedIndex script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
