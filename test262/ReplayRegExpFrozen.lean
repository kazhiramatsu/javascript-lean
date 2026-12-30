import ReplayBasis
import Test262RegExpFrozen

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpFrozenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpFrozen.lexAll body | throwError "unsupported frozen RegExp descriptors before and after test and exec script tokens"
  let some invocation := RegExpFrozen.parse tokens | throwError "unsupported frozen RegExp descriptors before and after test and exec script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
