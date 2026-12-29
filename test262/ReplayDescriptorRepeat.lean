import ReplayBasis
import Test262DescriptorRepeat

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "descriptorRepeatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DescriptorRepeat.lexAll body | throwError "unsupported repeated descriptor comparison script tokens"
  let some invocation := DescriptorRepeat.parse tokens | throwError "unsupported repeated descriptor comparison script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
