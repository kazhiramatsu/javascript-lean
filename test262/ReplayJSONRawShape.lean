import ReplayBasis
import JModelJSONRawShapeFile
import Test262JSONRawShape

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonRawShapeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONRawShape.lexAll body | throwError "unsupported frozen JSON raw object script tokens"
  let some invocation := JSONRawShape.parse tokens | throwError "unsupported frozen JSON raw object script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
