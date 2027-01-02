import ReplayBasis
import JModelJSONRawBrandFile
import Test262JSONRawBrand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonRawBrandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONRawBrand.lexAll body | throwError "unsupported isRawJSON brand script tokens"
  let some invocation := JSONRawBrand.parse tokens | throwError "unsupported isRawJSON brand script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
