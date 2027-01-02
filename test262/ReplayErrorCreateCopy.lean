import ReplayBasis
import Test262ErrorCreateCopy
import FlowErrorCreateFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "errorCreateCopySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ErrorCreateCopy.lexAll body | throwError "unsupported Error descriptor creation script tokens"
  let some invocation := ErrorCreateCopy.parse tokens | throwError "unsupported Error descriptor creation script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
