import ReplayBasis
import JModelProxyDelegateFile
import Test262ProxyDelegate

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "proxyDelegateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyDelegate.lexAll body | throwError "unsupported proxyDelegate token"
  let some p := ProxyDelegate.parse ts | throwError "unsupported proxyDelegate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
