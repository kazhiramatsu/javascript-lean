import ReplayBasis
import Test262SmClassConstruct

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassConstruct%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassConstruct.lex body | throwError "unsupported SmClassConstruct token"
  let some p := SmClassConstruct.parse ts | throwError "invalid SmClassConstruct test syntax"
  return Lean.toExpr (ts,p)
