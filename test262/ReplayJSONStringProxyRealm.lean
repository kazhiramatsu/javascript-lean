import ReplayBasis
import JModelJSONProxyRealmFile
import Test262JSONStringProxyRealm

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonStringProxyRealmSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONStringProxyRealm.lexAll body | throwError "unsupported JSON cross-realm replacer script tokens"
  let some invocation := JSONStringProxyRealm.parse tokens | throwError "unsupported JSON cross-realm replacer script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
