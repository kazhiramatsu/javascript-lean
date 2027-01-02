import ReplayBasis
import JModelJSONCoercionFile
import Test262JSONCoercion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonCoercionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONCoercion.lexAll body | throwError "unsupported JSON coercion script tokens"
  let some invocation := JSONCoercion.parse tokens | throwError "unsupported JSON coercion script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
