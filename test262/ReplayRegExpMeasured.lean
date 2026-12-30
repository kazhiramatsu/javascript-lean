import ReplayBasis
import Test262RegExpMeasured

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpMeasuredSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpMeasured.lexAll body | throwError "unsupported numbered and named capture assertions script tokens"
  let some invocation := RegExpMeasured.parse tokens | throwError "unsupported numbered and named capture assertions script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
