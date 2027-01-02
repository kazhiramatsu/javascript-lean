import ReplayBasis
import Test262StringUnits
import FlowClassStringUnitsFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stringUnits%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringUnits.lex body | throwError "unsupported StringUnits token"
  let some p := StringUnits.parse ts | throwError "invalid StringUnits test syntax"
  return Lean.toExpr (ts,p)
