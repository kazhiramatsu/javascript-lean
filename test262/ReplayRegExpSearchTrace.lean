import ReplayBasis
import Test262RegExpSearchTrace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpSearchTraceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpSearchTrace.lexAll body | throwError "unsupported borrowed Symbol.search with lastIndex accessors and proxy match results script tokens"
  let some invocation := RegExpSearchTrace.parse tokens | throwError "unsupported borrowed Symbol.search with lastIndex accessors and proxy match results script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
