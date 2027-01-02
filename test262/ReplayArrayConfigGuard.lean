import ReplayBasis
import JModelArrayConfigGuard
import Test262ArrayConfigGuard

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "arrayConfigGuardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArrayConfigGuard.lexAll body | throwError "unsupported array configurable length script tokens"
  let some invocation := ArrayConfigGuard.parse tokens | throwError "unsupported array configurable length script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
