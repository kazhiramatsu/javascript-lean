import ReplayBasis
import JModelKeyOperandFile
import Test262KeyOperand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "keyOperandSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := KeyOperand.lexAll body | throwError "unsupported key operand script tokens"
  let some invocation := KeyOperand.parse tokens | throwError "unsupported key operand script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
