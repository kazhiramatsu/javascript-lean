import ReplayBasis
import Test262DateDisplayInvalid

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateDisplayInvalidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateDisplayInvalid.lexAll body | throwError "unsupported Date invalid string results script tokens"
  let some invocation := DateDisplayInvalid.parse tokens | throwError "unsupported Date invalid string results script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
