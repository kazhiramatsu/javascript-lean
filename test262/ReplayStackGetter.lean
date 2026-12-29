import ReplayBasis
import Test262StackGetter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stackGetter%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StackGetter.lex body | throwError "unsupported StackGetter token"
  let some p := StackGetter.parse ts | throwError "invalid StackGetter test syntax"
  return Lean.toExpr (ts,p)
