import ReplayBasis
import JModelProxyActiveFile
import Test262ProxyForward

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "proxyForwardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyForward.lexAll body | throwError "unsupported proxyForward token"
  let some p := ProxyForward.parse ts | throwError "unsupported proxyForward script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
