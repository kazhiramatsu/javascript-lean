import ReplayBasis
import Test262DynamicConstruction

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dynamicConstructionSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DynamicConstruction.lexAll body | throwError "unsupported dynamic invocation and construction script tokens"
  let some invocation := DynamicConstruction.parse tokens | throwError "unsupported dynamic invocation and construction script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
