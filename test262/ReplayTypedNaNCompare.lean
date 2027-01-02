import ReplayBasis
import Test262TypedNaNCompare
import FlowTypedNaNCompareFile
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "typedNaNCompareSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedNaNCompare.lexAll body | throwError "unsupported typedNaNCompare token"
  let some p := TypedNaNCompare.parse ts | throwError "unsupported typedNaNCompare script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
