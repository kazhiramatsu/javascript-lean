import ReplayBasis
import Test262RegExpReceiver

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpReceiverSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpReceiver.lexAll body | throwError "unsupported symbol-named RegExp methods on primitive receivers script tokens"
  let some invocation := RegExpReceiver.parse tokens | throwError "unsupported symbol-named RegExp methods on primitive receivers script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
