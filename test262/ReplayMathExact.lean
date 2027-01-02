import ReplayBasis
import JModelMathScript
import Test262MathExact

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "mathExactSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := MathExact.lexAll body | throwError "unsupported exact math script tokens"
  let some invocation := MathExact.parse tokens | throwError "unsupported exact math script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
