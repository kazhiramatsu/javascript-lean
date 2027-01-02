import ReplayBasis
import JModelArraySortHooks
import Test262ArraySortHooks

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arraySortHooksSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySortHooks.lexAll body | throwError "unsupported arraySortHooks token"
  let some p := ArraySortHooks.parse ts | throwError "unsupported arraySortHooks script"
  return Lean.toExpr (ts,p)
