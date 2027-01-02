import ReplayBasis
import Test262ArrayFlatLike
import JModelArrayClient
import JModelFlatLike

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayFlatLikeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlatLike.lexAll body | throwError "unsupported arrayFlatLike token"
  let some p := ArrayFlatLike.parse ts | throwError "unsupported arrayFlatLike script"
  return Lean.toExpr (ts,p)

elab "arrayFlatLikeCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayFlatLike.lexAll body | throwError "unsupported arrayFlatLikeCompare token"
  let some p := ArrayFlatLike.parse ts | throwError "unsupported arrayFlatLikeCompare script"
  return Lean.toExpr (ts,p)
