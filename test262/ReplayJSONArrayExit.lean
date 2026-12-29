import ReplayBasis
import Test262JSONArrayExit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonArrayExitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONArrayExit.lexAll body | throwError "unsupported JSON array exit script tokens"
  let some invocation := JSONArrayExit.parse tokens | throwError "unsupported JSON array exit script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
