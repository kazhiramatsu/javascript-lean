import ReplayBasis
import Test262DateInstantBrand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dateInstantBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateInstantBrand.lexAll body | throwError "unsupported Date instant brand script tokens"
  let some invocation := DateInstantBrand.parse tokens | throwError "unsupported Date instant brand script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
