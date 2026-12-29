import ReplayBasis
import Test262DynamicLookup

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "dynamicLookupSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DynamicLookup.lexAll body | throwError "unsupported dynamic global lookup script tokens"
  let some invocation := DynamicLookup.parse tokens | throwError "unsupported dynamic global lookup script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
