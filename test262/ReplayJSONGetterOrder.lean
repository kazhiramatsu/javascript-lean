import ReplayBasis
import Test262JSONGetterOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonGetterOrderSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONGetterOrder.lexAll body | throwError "unsupported JSON getter order script tokens"
  let some invocation := JSONGetterOrder.parse tokens | throwError "unsupported JSON getter order script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
