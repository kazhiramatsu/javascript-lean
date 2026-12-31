import ReplayBasis
import Test262FunctionProxyThrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "functionProxyThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionProxyThrow.lexAll body | throwError "unsupported revoking a constructor through prototype lookup script tokens"
  let some invocation := FunctionProxyThrow.parse tokens | throwError "unsupported revoking a constructor through prototype lookup script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
