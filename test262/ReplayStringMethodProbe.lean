import ReplayBasis
import Test262StringMethodProbe

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringMethodProbeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringMethodProbe.lexAll body | throwError "unsupported method length followed by a descriptor probe script tokens"
  let some invocation := StringMethodProbe.parse tokens | throwError "unsupported method length followed by a descriptor probe script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,DataViewNumericScan.first a,DataViewNumericScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
