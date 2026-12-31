import ReplayBasis
import Test262FunctionBuiltinLength

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "functionBuiltinLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := FunctionBuiltinLength.lexAll body | throwError "unsupported builtin length edits script tokens"
  let some invocation := FunctionBuiltinLength.parse tokens | throwError "unsupported builtin length edits script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
