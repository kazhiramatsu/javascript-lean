import ReplayBasis
import Test262RegExpFlagViews

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpFlagViewsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpFlagViews.lexAll body | throwError "unsupported generic and inherited RegExp flags script tokens"
  let some invocation := RegExpFlagViews.parse tokens | throwError "unsupported generic and inherited RegExp flags script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
