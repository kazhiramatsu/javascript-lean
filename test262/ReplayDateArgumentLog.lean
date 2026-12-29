import ReplayBasis
import Test262DateArgumentLog

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateArgumentLogSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateArgumentLog.lexAll body | throwError "unsupported Date default hint and arguments script tokens"
  let some invocation := DateArgumentLog.parse tokens | throwError "unsupported Date default hint and arguments script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
