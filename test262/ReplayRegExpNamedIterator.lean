import ReplayBasis
import Test262RegExpNamedIterator

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpNamedIteratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpNamedIterator.lexAll body | throwError "unsupported named capture iteration and validators script tokens"
  let some invocation := RegExpNamedIterator.parse tokens | throwError "unsupported named capture iteration and validators script"
  let some point := RegExpNamedIterator.proposal invocation | throwError "first iterator call failed"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,point,a.utf8ByteSize,b.utf8ByteSize))
