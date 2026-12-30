import ReplayBasis
import Test262StringFrameCalls

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringFrameCallsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringFrameCalls.lexAll body | throwError "unsupported local string method calls script tokens"
  let some invocation := StringFrameCalls.parse tokens | throwError "unsupported local string method calls script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
