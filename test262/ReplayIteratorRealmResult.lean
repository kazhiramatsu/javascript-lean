import ReplayBasis
import Test262IteratorRealmResult

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorRealmResultSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorRealmResult.lexAll body | throwError "unsupported iterator realm results script tokens"
  let some invocation := IteratorRealmResult.parse tokens | throwError "unsupported iterator realm results script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
