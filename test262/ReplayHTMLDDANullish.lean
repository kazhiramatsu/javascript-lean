import ReplayBasis
import Test262HTMLDDANullish

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 7000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262

elab "htmlDDANullishSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := HTMLDDANullish.proposal body
    | throwError "unsupported nullish-coalescing segment or boundary"
  return Lean.ShareCommon.shareCommon (Lean.toExpr parts)
