import ReplayBasis
import Test262RegExpNamedSeparator

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpNamedSeparatorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpNamedSeparator.lexAll body | throwError "unsupported named capture splitting script tokens"
  let some invocation := RegExpNamedSeparator.parse tokens | throwError "unsupported named capture splitting script"
  let some point := RegExpNamedSeparator.proposal invocation | throwError "first split failed"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,point,a.utf8ByteSize,b.utf8ByteSize))
