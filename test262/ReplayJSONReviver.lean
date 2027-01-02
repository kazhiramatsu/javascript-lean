import ReplayBasis
import JModelJSONReviverFile
import Test262JSONReviver

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonReviverSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONReviver.lexAll body | throwError "unsupported JSON reviver script tokens"
  let some invocation := JSONReviver.parse tokens | throwError "unsupported JSON reviver script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
