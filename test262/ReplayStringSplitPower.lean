import ReplayBasis
import Test262StringSplitPower

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

elab "stringSplitPowerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringSplitPower.lexAll body | throwError "unsupported conditional split limits script tokens"
  let some invocation := StringSplitPower.parse tokens | throwError "unsupported conditional split limits script"
  let (a,b) := ArrayScan.chunks body
  return Lean.ShareCommon.shareCommon (Lean.toExpr
    (a,b,StringSplitPowerScan.first a,StringSplitPowerScan.second a b,tokens,invocation,a.utf8ByteSize,b.utf8ByteSize))
