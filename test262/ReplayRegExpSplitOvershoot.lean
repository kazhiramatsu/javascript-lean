import ReplayBasis
import Test262RegExpSplitOvershoot

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpSplitOvershootSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpSplitOvershoot.lexAll body | throwError "unsupported species accessors and lastIndex beyond the split subject script tokens"
  let some invocation := RegExpSplitOvershoot.parse tokens | throwError "unsupported species accessors and lastIndex beyond the split subject script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
