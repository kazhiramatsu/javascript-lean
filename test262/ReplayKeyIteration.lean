import ReplayBasis
import JModelKeyIterationFile
import Test262KeyIteration

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "keyIterationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := KeyIteration.lexAll body | throwError "unsupported key iteration script tokens"
  let some invocation := KeyIteration.parse tokens | throwError "unsupported key iteration script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
