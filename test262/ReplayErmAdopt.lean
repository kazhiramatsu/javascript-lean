import ReplayBasis
import Test262ErmAdopt

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermAdopt%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmAdopt.lex body | throwError "unsupported ErmAdopt token"
  let some p := ErmAdopt.parse ts | throwError "invalid ErmAdopt test syntax"
  return Lean.toExpr (ts,p)
