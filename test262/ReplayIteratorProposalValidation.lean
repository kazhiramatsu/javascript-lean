import ReplayBasis
import Test262IteratorProposalValidation

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalValidationSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalValidation.lexAll body | throwError "unsupported draft iterator Validation script tokens"
  let some invocation := IteratorProposalValidation.parse tokens | throwError "unsupported draft iterator Validation script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
