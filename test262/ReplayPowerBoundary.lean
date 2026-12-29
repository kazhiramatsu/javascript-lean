import ReplayBasis
import Test262PowerBoundary

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "powerBoundary%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PowerBoundary.lex body | throwError "unsupported PowerBoundary token"
  let some p := PowerBoundary.parse ts | throwError "invalid PowerBoundary test syntax"
  return Lean.toExpr (ts,p)
