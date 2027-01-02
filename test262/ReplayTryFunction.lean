import ReplayBasis
import Test262TryFunction
import FlowTryFunctionFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "tryFunction%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryFunction.lex body | throwError "unsupported protected call token"
  let some p := TryFunction.parse ts | throwError "invalid protected call test syntax"
  return Lean.toExpr (ts,p)
