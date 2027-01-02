import ReplayBasis
import Test262ArrayConcatClass
import JModelArrayClient
import JModelConcatResult

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayConcatClassSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatClass.lexAll body | throwError "unsupported arrayConcatClass token"
  let some p := ArrayConcatClass.parse ts | throwError "unsupported arrayConcatClass script"
  return Lean.toExpr (ts,p)
