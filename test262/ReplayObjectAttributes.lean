import ReplayBasis
import Test262ObjectAttributes

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "objectAttributes%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ObjectAttributes.lex body | throwError "unsupported ObjectAttributes token"
  let some p := ObjectAttributes.parse ts | throwError "invalid ObjectAttributes test syntax"
  return Lean.toExpr (ts,p)
