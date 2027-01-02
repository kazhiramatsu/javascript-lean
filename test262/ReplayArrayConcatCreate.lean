import ReplayBasis
import Test262ArrayConcatCreate
import JModelArrayClient
import JModelConcatResult

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "arrayConcatCreateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatCreate.lexAll body | throwError "unsupported arrayConcatCreate token"
  let some p := ArrayConcatCreate.parse ts | throwError "unsupported arrayConcatCreate script"
  return Lean.toExpr (ts,p)

elab "arrayConcatCreatePropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayConcatCreate.lexAll body | throwError "unsupported arrayConcatCreateProperty token"
  let some p := ArrayConcatCreate.parse ts | throwError "unsupported arrayConcatCreateProperty script"
  return Lean.toExpr (ts,p)
