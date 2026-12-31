import ReplayBasis
import Test262FunctionProtoFields

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionProtoFieldsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionProtoFields.lexAll body | throwError "unsupported Function prototype fields script tokens"
  let some invocation := FunctionProtoFields.parse tokens | throwError "unsupported Function prototype fields script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
