import ReplayBasis
import Test262StringCodeHooks
import FlowClassStringCodeHooksFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringCodeHooksSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringCodeHooks.lexAll body | throwError "unsupported String numeric conversion hooks script tokens"
  let some invocation := StringCodeHooks.parse tokens | throwError "unsupported String numeric conversion hooks script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringCodeScan.first a,StringCodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
