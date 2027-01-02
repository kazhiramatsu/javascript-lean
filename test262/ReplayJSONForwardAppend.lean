import ReplayBasis
import JModelJSONForwardAppendFile
import Test262JSONForwardAppend

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonForwardAppendSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONForwardAppend.lexAll body | throwError "unsupported JSON forward append script tokens"
  let some invocation := JSONForwardAppend.parse tokens | throwError "unsupported JSON forward append script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
