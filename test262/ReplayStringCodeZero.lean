import ReplayBasis
import Test262StringCodeZero
import FlowClassStringCodeZeroFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringCodeZeroSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringCodeZero.lexAll body | throwError "unsupported String code reciprocal zero checks script tokens"
  let some invocation := StringCodeZero.parse tokens | throwError "unsupported String code reciprocal zero checks script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringCodeScan.first a,StringCodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
