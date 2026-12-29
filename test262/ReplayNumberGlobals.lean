import ReplayBasis
import Test262NumberGlobals

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numberGlobals%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumberGlobals.lex body | throwError "unsupported NumberGlobals token"
  let some p := NumberGlobals.parse ts | throwError "invalid NumberGlobals test syntax"
  return Lean.toExpr (ts,p)
