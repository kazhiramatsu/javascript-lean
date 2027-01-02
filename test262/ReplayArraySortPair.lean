import ReplayBasis
import JModelArraySortPair
import Test262ArraySortPair

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arraySortPairSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySortPair.lexAll body | throwError "unsupported arraySortPair token"
  let some p := ArraySortPair.parse ts | throwError "unsupported arraySortPair script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
