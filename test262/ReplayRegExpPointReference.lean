import ReplayBasis
import Test262RegExpPointReference

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpPointReferenceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpPointReference.lexAll body | throwError "unsupported Unicode capture boundary script tokens"
  let some invocation := RegExpPointReference.parse tokens | throwError "unsupported Unicode capture boundary script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpTemplateScan.first a,RegExpTemplateScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
