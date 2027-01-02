import ReplayBasis
import Test262RegExpCaptureReset
import FlowClassCaptureFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpCaptureResetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpCaptureReset.lexAll body | throwError "unsupported capture resets in repeated alternatives and backreferences script tokens"
  let some invocation := RegExpCaptureReset.parse tokens | throwError "unsupported capture resets in repeated alternatives and backreferences script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpUnicodeScan.first a,RegExpUnicodeScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
