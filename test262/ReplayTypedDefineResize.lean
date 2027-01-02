import ReplayBasis
import Test262TypedDefineResize
import FlowTypedDefineResizeFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "typedDefineResizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := TypedDefineResize.lexAll body | throwError "unsupported resizing during property key coercion script tokens"
  let some invocation := TypedDefineResize.parse tokens | throwError "unsupported resizing during property key coercion script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
