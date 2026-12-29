import ReplayBasis
import Test262IteratorProposalProperties

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := JsProof.Values.Source.lexAll body | throwError "unsupported iterator proposal properties script tokens"
  let some invocation := JsProof.Test262.Properties.parse tokens | throwError "unsupported iterator proposal properties script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
