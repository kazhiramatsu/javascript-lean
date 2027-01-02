import ReplayBasis
import JModelJSONStringifyFile
import Test262JSONStringify

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonStringifySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONStringify.lexAll body | throwError "unsupported JSON serialization script tokens"
  let some invocation := JSONStringify.parse tokens | throwError "unsupported JSON serialization script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
