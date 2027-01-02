import ReplayBasis
import JModelJSONSourceContainerFile
import Test262JSONSourceContainer

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonSourceContainerSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONSourceContainer.lexAll body | throwError "unsupported JSON source containers script tokens"
  let some invocation := JSONSourceContainer.parse tokens | throwError "unsupported JSON source containers script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
