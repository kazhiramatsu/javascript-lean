import ReplayBasis
import JModelJSONEscapesFile
import Test262JSONStringEscapes

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonStringEscapesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONStringEscapes.lexAll body | throwError "unsupported JSON escape dictionary script tokens"
  let some invocation := JSONStringEscapes.parse tokens | throwError "unsupported JSON escape dictionary script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation,JSONStringEscapes.expected invocation))
