import ReplayBasis
import Test262ArrayConcatAccess
import JModelArrayClient
import JModelConcatPhases

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayConcatAccessSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatAccess.lexAll body | throwError "unsupported arrayConcatAccess token"
  let some p := ArrayConcatAccess.parse ts | throwError "unsupported arrayConcatAccess script"
  return Lean.toExpr (ts,p)
