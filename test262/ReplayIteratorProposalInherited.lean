import ReplayBasis
import Test262IteratorProposalInherited

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalInheritedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalInherited.lexAll body | throwError "unsupported draft iterator Inherited script tokens"
  let some invocation := IteratorProposalInherited.parse tokens | throwError "unsupported draft iterator Inherited script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
