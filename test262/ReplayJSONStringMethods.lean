import ReplayBasis
import JModelJSONStringMethodsFile
import Test262JSONStringMethods

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonStringMethodsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONStringMethods.lexAll body | throwError "unsupported JSON method conversion script tokens"
  let some invocation := JSONStringMethods.parse tokens | throwError "unsupported JSON method conversion script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
