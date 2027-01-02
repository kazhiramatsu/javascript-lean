import ReplayBasis
import JModelJSONProxyFile
import Test262JSONStringProxy

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonStringProxySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONStringProxy.lexAll body | throwError "unsupported JSON serialization through proxies script tokens"
  let some invocation := JSONStringProxy.parse tokens | throwError "unsupported JSON serialization through proxies script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
