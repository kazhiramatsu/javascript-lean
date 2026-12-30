import ReplayBasis
import Test262RegExpSplitSwap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpSplitSwapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpSplitSwap.lexAll body | throwError "unsupported split limit valueOf updating an inherited exec method script tokens"
  let some invocation := RegExpSplitSwap.parse tokens | throwError "unsupported split limit valueOf updating an inherited exec method script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
