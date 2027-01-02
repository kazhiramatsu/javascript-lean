import ReplayBasis
import JModelJSONForwardReplaceFile
import Test262JSONForwardReplace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonForwardReplaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONForwardReplace.lexAll body | throwError "unsupported JSON forward replacement script tokens"
  let some invocation := JSONForwardReplace.parse tokens | throwError "unsupported JSON forward replacement script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
