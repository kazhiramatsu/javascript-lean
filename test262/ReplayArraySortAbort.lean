import ReplayBasis
import Test262ArraySortAbort

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arraySortAbortSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArraySortAbort.lexAll body | throwError "unsupported arraySortAbort token"
  let some p := ArraySortAbort.parse ts | throwError "unsupported arraySortAbort script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
