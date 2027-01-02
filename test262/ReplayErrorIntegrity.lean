import ReplayBasis
import Test262ErrorIntegrity
import FlowErrorIntegrityFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "errorIntegritySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ErrorIntegrity.lexAll body | throwError "unsupported fresh native error integrity script tokens"
  let some invocation := ErrorIntegrity.parse tokens | throwError "unsupported fresh native error integrity script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
