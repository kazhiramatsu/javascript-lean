import ReplayBasis
import Test262ArgumentPoisonMetadata

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "argumentPoisonMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArgumentPoisonMetadata.lexAll body | throwError "unsupported arguments poison metadata script tokens"
  let some invocation := ArgumentPoisonMetadata.parse tokens | throwError "unsupported arguments poison metadata script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
