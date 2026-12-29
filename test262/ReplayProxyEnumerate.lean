import ReplayBasis
import Test262ProxyEnumerate

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "proxyEnumerateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyEnumerate.lexAll body | throwError "unsupported proxyEnumerate token"
  let some p := ProxyEnumerate.parse ts | throwError "unsupported proxyEnumerate script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
