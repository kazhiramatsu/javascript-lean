import ReplayBasis
import Test262DateNoSlot

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateNoSlotSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateNoSlot.lexAll body | throwError "unsupported Date slot requirement script tokens"
  let some invocation := DateNoSlot.parse tokens | throwError "unsupported Date slot requirement script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
