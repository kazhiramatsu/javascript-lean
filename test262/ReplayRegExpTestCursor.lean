import ReplayBasis
import Test262RegExpTestCursor

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpTestCursorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpTestCursor.lexAll body | throwError "unsupported post-test cursor reads across literal reassignment script tokens"
  let some invocation := RegExpTestCursor.parse tokens | throwError "unsupported post-test cursor reads across literal reassignment script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
