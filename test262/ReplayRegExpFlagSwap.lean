import ReplayBasis
import Test262RegExpFlagSwap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "regExpFlagSwapSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := RegExpFlagSwap.lexAll body | throwError "unsupported flag getter replacing exec before the first global call script tokens"
  let some invocation := RegExpFlagSwap.parse tokens | throwError "unsupported flag getter replacing exec before the first global call script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,RegExpArrowScan.first a,RegExpArrowScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
