import ReplayBasis
import Test262SmClassProperty

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassProperty%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassProperty.lex body | throwError "unsupported SmClassProperty token"
  let some p := SmClassProperty.parse ts | throwError "invalid SmClassProperty test syntax"
  return Lean.toExpr (ts,p)
