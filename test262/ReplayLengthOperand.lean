import ReplayBasis
import Test262LengthOperand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "lengthOperandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := LengthOperand.lexAll body | throwError "unsupported length operand script tokens"
  let some invocation := LengthOperand.parse tokens | throwError "unsupported length operand script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
