import ReplayBasis
import Test262IteratorProposalSurface

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "iteratorProposalSurfaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := IteratorProposalSurface.lexAll body | throwError "unsupported draft iterator Surface script tokens"
  let some invocation := IteratorProposalSurface.parse tokens | throwError "unsupported draft iterator Surface script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
