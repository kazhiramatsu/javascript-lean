import ReplayBasis
import Test262StringRawTag
import FlowClassStringTagFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open JsProof.Test262

elab "stringRawTagSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := StringRawTag.lexAll body | throwError "unsupported String.raw tagged templates script tokens"
  let some invocation := StringRawTag.parse tokens | throwError "unsupported String.raw tagged templates script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (tokens,invocation))
