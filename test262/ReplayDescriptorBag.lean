import ReplayBasis
import Test262DescriptorBag

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "descriptorBagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DescriptorBag.lexAll body | throwError "unsupported descriptor bag script tokens"
  let some invocation := DescriptorBag.parse tokens | throwError "unsupported descriptor bag script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
