import ReplayBasis
import JModelJSONSourceScalarFile
import Test262JSONSourceScalar

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "jsonSourceScalarSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JSONSourceScalar.lexAll body | throwError "unsupported JSON source scalar script tokens"
  let some invocation := JSONSourceScalar.parse tokens | throwError "unsupported JSON source scalar script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
