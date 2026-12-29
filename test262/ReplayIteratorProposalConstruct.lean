import ReplayBasis
import Test262IteratorProposalConstruct

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalConstructSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalConstruct.lexAll body | throwError "unsupported draft iterator Construct script tokens"
  let some invocation := IteratorProposalConstruct.parse tokens | throwError "unsupported draft iterator Construct script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
