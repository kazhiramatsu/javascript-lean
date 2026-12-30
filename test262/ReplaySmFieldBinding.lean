import ReplayBasis
import Test262SmFieldBinding

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smFieldBinding%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmFieldBinding.lex body | throwError "unsupported SmFieldBinding token"
  let some p := SmFieldBinding.parse ts | throwError "invalid SmFieldBinding test syntax"
  return Lean.toExpr (ts,p)
