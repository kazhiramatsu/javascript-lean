import ReplayBasis
import Test262DateLocalISO

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateLocalISOSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateLocalISO.lexAll body | throwError "unsupported Date adjusted local ISO script tokens"
  let some invocation := DateLocalISO.parse tokens | throwError "unsupported Date adjusted local ISO script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
