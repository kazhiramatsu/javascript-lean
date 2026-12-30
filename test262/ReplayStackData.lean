import ReplayBasis
import Test262StackData

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stackData%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StackData.lex body | throwError "unsupported StackData token"
  let some p := StackData.parse ts | throwError "invalid StackData test syntax"
  return Lean.toExpr (ts,p)
