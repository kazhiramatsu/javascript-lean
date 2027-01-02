import ReplayBasis
import Test262StringLocaleFallback
import FlowClassStringFallbackLocaleFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringLocaleFallbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringLocaleFallback.lexAll body | throwError "unsupported toString then valueOf script tokens"
  let some invocation := StringLocaleFallback.parse tokens | throwError "unsupported toString then valueOf script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
