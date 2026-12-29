import ReplayBasis
import Test262UsingCheckpoint

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "usingCheckpointSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UsingCheckpoint.lexAll body | throwError "unsupported usingCheckpoint token"
  let some p := UsingCheckpoint.parse ts | throwError "unsupported usingCheckpoint script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
