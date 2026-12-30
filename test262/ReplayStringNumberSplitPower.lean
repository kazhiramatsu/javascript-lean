import ReplayBasis
import Test262StringNumberSplitPower

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringNumberSplitPowerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringNumberSplitPower.lexAll body | throwError "unsupported numeric split and Math.pow script tokens"
  let some invocation := StringNumberSplitPower.parse tokens | throwError "unsupported numeric split and Math.pow script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringSplitPowerScan.first a,StringSplitPowerScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
