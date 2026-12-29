import ReplayBasis
import Test262IteratorQuota

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorQuotaSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorQuota.lexAll body | throwError "unsupported iterator quota script tokens"
  let some invocation := IteratorQuota.parse tokens | throwError "unsupported iterator quota script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
