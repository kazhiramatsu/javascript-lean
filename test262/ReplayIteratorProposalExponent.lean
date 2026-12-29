import ReplayBasis
import Test262IteratorProposalExponent

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalExponentSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalExponent.lexAll body | throwError "unsupported draft iterator Exponent script tokens"
  let some invocation := IteratorProposalExponent.parse tokens | throwError "unsupported draft iterator Exponent script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
