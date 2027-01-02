import ReplayBasis
import Test262TryLoop
import FlowTryLoopFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "tryLoop%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TryLoop.lex body | throwError "unsupported try block token"
  let some p := TryLoop.parse ts | throwError "invalid try block test syntax"
  return Lean.toExpr (ts,p)
