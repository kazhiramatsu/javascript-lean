import ReplayBasis
import JModelProxyLineageFile
import Test262ProxyLineage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "proxyLineageSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ProxyLineage.lexAll body | throwError "unsupported isPrototypeOf trap script tokens"
  let some invocation := ProxyLineage.parse tokens | throwError "unsupported isPrototypeOf trap script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
