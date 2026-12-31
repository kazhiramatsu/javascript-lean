import ReplayBasis
import Test262SmTypedOwn

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedOwn%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedOwn.lex body | throwError "unsupported SmTypedOwn token"
  let some p := SmTypedOwn.parse ts | throwError "invalid SmTypedOwn test syntax"
  return Lean.toExpr (ts,p)
