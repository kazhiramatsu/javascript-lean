import ReplayBasis
import JModelNumberFile
import Test262NumberFormat

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numberFormatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumberFormat.lexAll body | throwError "unsupported numberFormat token"
  let some p := NumberFormat.parse ts | throwError "unsupported numberFormat script"
  return Lean.toExpr (ts,p)
