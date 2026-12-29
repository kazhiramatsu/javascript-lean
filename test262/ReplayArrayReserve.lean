import ReplayBasis
import Test262ArrayReserve

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayReserveSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayReserve.lexAll body | throwError "unsupported arrayReserve token"
  let some p := ArrayReserve.parse ts | throwError "unsupported arrayReserve script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
