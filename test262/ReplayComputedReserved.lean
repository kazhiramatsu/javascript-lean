import ReplayBasis
import Test262ComputedReserved
import FlowClassReservedFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "computedReserved%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ComputedReserved.lex body | throwError "unsupported ComputedReserved token"
  let some p := ComputedReserved.parse ts | throwError "invalid ComputedReserved test syntax"
  return Lean.toExpr (ts,p)
