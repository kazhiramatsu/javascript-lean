import ReplayBasis
import JModelJSONDirectFile
import Test262JSONDirect

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonDirectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONDirect.lexAll body | throwError "unsupported JSON direct script tokens"
  let some invocation := JSONDirect.parse tokens | throwError "unsupported JSON direct script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
