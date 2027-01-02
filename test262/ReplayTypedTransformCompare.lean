import ReplayBasis
import Test262TypedTransform
import FlowTypedTransformFile

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedTransformCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedTransform.lexAll body | throwError "unsupported typedTransformCompare token"
  let some p := TypedTransform.parse .compare ts | throwError "unsupported typedTransformCompare script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
