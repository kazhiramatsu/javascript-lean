import ReplayBasis
import Test262ArraySortShort

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arraySortShortSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySortShort.lexAll body | throwError "unsupported arraySortShort token"
  let some p := ArraySortShort.parse ts | throwError "unsupported arraySortShort script"
  return Lean.toExpr (ts,p)
