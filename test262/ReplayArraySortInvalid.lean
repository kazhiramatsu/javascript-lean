import ReplayBasis
import JModelArraySortInvalid
import Test262ArraySortInvalid

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arraySortInvalidSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySortInvalid.lexAll body | throwError "unsupported arraySortInvalid token"
  let some p := ArraySortInvalid.parse ts | throwError "unsupported arraySortInvalid script"
  return Lean.toExpr (ts,p)
