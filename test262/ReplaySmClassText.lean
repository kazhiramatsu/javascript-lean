import ReplayBasis
import Test262SmClassText

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassText%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassText.lex body | throwError "unsupported SmClassText token"
  let some p := SmClassText.parse ts | throwError "invalid SmClassText test syntax"
  return Lean.toExpr (ts,p)
