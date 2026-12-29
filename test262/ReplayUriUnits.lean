import ReplayBasis
import Test262UriUnits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "uriUnits%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := UriUnits.lex body | throwError "unsupported UriUnits token"
  let some p := UriUnits.parse ts | throwError "invalid UriUnits test syntax"
  return Lean.toExpr (ts,p)
