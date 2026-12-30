import ReplayBasis
import Test262RegExpIndexCounter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpIndexCounterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpIndexCounter.lexAll body | throwError "unsupported lastIndex conversion side effects on a non-stateful RegExp script tokens"
  let some invocation := RegExpIndexCounter.parse tokens | throwError "unsupported lastIndex conversion side effects on a non-stateful RegExp script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpIndexCounterScan.first a,RegExpIndexCounterScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
