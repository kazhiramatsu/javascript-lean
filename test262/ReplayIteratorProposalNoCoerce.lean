import ReplayBasis
import Test262IteratorProposalNoCoerce

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalNoCoerceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalNoCoerce.lexAll body | throwError "unsupported draft iterator NoCoerce script tokens"
  let some invocation := IteratorProposalNoCoerce.parse tokens | throwError "unsupported draft iterator NoCoerce script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
