import ReplayBasis
import JModelArrayIndexProbe
import Test262ArrayWritableProbe

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "arrayWritableProbeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := ArrayWritableProbe.lexAll body | throwError "unsupported array writable probe script tokens"
  let some invocation := ArrayWritableProbe.parse tokens | throwError "unsupported array writable probe script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
