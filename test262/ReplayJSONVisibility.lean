import ReplayBasis
import JModelJSONVisibilityFile
import Test262JSONVisibility

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonVisibilitySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONVisibility.lexAll body | throwError "unsupported JSON proxy visibility script tokens"
  let some invocation := JSONVisibility.parse tokens | throwError "unsupported JSON proxy visibility script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
