import ReplayBasis
import Test262DateISO

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateISOSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateISO.lexAll body | throwError "unsupported Date ISO script tokens"
  let some invocation := DateISO.parse tokens | throwError "unsupported Date ISO script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
