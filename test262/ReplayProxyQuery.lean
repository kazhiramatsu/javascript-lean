import ReplayBasis
import JModelProxyQueryFile
import Test262ProxyQuery

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "proxyQuerySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyQuery.lexAll body | throwError "unsupported proxyQuery token"
  let some p := ProxyQuery.parse ts | throwError "unsupported proxyQuery script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
