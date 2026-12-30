import ReplayBasis
import Test262DateWrappedText

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "dateWrappedTextSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateWrappedText.lexAll body | throwError "unsupported Date constructor from boxed ISO text script tokens"
  let some invocation := DateWrappedText.parse tokens | throwError "unsupported Date constructor from boxed ISO text script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringLiteralScan.first a,StringLiteralScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
