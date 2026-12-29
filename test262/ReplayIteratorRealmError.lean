import ReplayBasis
import Test262IteratorRealmError

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorRealmErrorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorRealmError.lexAll body | throwError "unsupported iterator realm errors script tokens"
  let some invocation := IteratorRealmError.parse tokens | throwError "unsupported iterator realm errors script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
