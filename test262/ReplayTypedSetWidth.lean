import ReplayBasis
import Test262TypedSetWidth
import FlowTypedSetWidthFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedSetWidthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedSetWidth.lexAll body | throwError "unsupported typedSetWidth token"
  let some p := TypedSetWidth.parse ts | throwError "unsupported typedSetWidth script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
