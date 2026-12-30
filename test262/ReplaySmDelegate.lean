import ReplayBasis
import Test262SmDelegate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smDelegate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmDelegate.lex body | throwError "unsupported SmDelegate token"
  let some p := SmDelegate.parse ts | throwError "invalid SmDelegate test syntax"
  return Lean.toExpr (ts,p)
