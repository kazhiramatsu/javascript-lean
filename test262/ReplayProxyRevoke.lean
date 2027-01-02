import ReplayBasis
import JModelProxyRevokeFile
import Test262ProxyRevoke

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "proxyRevokeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyRevoke.lexAll body | throwError "unsupported proxyRevoke token"
  let some p := ProxyRevoke.parse ts | throwError "unsupported proxyRevoke script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
