import ReplayBasis
import Test262RegExpSpaceProbe

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpSpaceProbeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpSpaceProbe.lexAll body | throwError "unsupported Anchored full-string whitespace probes script tokens"
  let some invocation := RegExpSpaceProbe.parse tokens | throwError "unsupported Anchored full-string whitespace probes script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
