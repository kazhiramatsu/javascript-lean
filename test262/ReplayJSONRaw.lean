import ReplayBasis
import JModelJSONRawFile
import Test262JSONRaw

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonRawSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONRaw.lexAll body | throwError "unsupported raw JSON validation script tokens"
  let some invocation := JSONRaw.parse tokens | throwError "unsupported raw JSON validation script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
