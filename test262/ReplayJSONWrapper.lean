import ReplayBasis
import JModelJSONPrototypeFile
import Test262JSONWrapper

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonWrapperSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONWrapper.lexAll body | throwError "unsupported JSON wrapper script tokens"
  let some invocation := JSONWrapper.parse tokens | throwError "unsupported JSON wrapper script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
