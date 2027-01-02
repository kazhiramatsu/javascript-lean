import ReplayBasis
import JModelArrayLengthRestore
import Test262ArrayLengthRestore

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "arrayLengthRestoreSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArrayLengthRestore.lexAll body | throwError "unsupported array length restoration script tokens"
  let some invocation := ArrayLengthRestore.parse tokens | throwError "unsupported array length restoration script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
