import ReplayBasis
import Test262RegExpReplaceCounter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpReplaceCounterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpReplaceCounter.lexAll body | throwError "unsupported post-increment in global replacement script tokens"
  let some invocation := RegExpReplaceCounter.parse tokens | throwError "unsupported post-increment in global replacement script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
