import ReplayBasis
import Test262ErmSuppressed

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "ermSuppressed%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErmSuppressed.lex body | throwError "unsupported ErmSuppressed token"
  let some p := ErmSuppressed.parse ts | throwError "invalid ErmSuppressed test syntax"
  return Lean.toExpr (ts,p)
