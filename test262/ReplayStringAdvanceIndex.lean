import ReplayBasis
import Test262StringAdvanceIndexReplay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
open JsProof.Test262

elab "stringAdvanceIndexSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringAdvanceIndex.lexAll body | throwError "unsupported Unicode String tokens"
  let some invocation := StringAdvanceIndex.parse tokens | throwError "unsupported Unicode String Script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
