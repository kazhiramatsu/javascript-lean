import ReplayBasis
import Test262SmSuperRefusal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smSuperRefusal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmSuperRefusal.lex body | throwError "unsupported SmSuperRefusal token"
  let some p := SmSuperRefusal.parse ts | throwError "invalid SmSuperRefusal test syntax"
  return Lean.toExpr (ts,p)
