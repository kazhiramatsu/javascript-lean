import ReplayBasis
import Test262DynamicMetadata

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dynamicMetadataSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DynamicMetadata.lexAll body | throwError "unsupported dynamic metadata script tokens"
  let some invocation := DynamicMetadata.parse tokens | throwError "unsupported dynamic metadata script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
