import ReplayBasis
import Test262NumberHooks

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "numberHooks%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := NumberHooks.lex body | throwError "unsupported NumberHooks token"
  let some p := NumberHooks.parse ts | throwError "invalid NumberHooks test syntax"
  return Lean.toExpr (ts,p)
