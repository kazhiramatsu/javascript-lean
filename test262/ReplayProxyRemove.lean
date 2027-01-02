import ReplayBasis
import JModelProxyRemoveFile
import Test262ProxyRemove

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "proxyRemoveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyRemove.lexAll body | throwError "unsupported proxyRemove token"
  let some p := ProxyRemove.parse ts | throwError "unsupported proxyRemove script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
