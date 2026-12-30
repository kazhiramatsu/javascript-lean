import ReplayBasis
import Test262RegExpResultProbe

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpResultProbeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpResultProbe.lexAll body | throwError "unsupported destructive property helper checks on match records script tokens"
  let some invocation := RegExpResultProbe.parse tokens | throwError "unsupported destructive property helper checks on match records script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpScan.first a,RegExpScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
