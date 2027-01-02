import ReplayBasis
import JModelJSONNumberFile
import Test262JSONStringNumber

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonStringNumberSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONStringNumber.lexAll body | throwError "unsupported JSON decimal matrix script tokens"
  let some invocation := JSONStringNumber.parse tokens | throwError "unsupported JSON decimal matrix script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
