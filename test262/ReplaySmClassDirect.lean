import ReplayBasis
import Test262SmClassDirect

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smClassDirect%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmClassDirect.lex body | throwError "unsupported SmClassDirect token"
  let some p := SmClassDirect.parse ts | throwError "invalid SmClassDirect test syntax"
  return Lean.toExpr (ts,p)
