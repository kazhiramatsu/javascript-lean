import ReplayBasis
import Test262EnumerationIntrinsic

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "enumerationIntrinsicSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := EnumerationIntrinsic.lexAll body | throwError "unsupported intrinsic enumeration script tokens"
  let some invocation := EnumerationIntrinsic.parse tokens | throwError "unsupported intrinsic enumeration script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
