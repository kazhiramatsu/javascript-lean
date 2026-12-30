import ReplayBasis
import Test262TargetLines

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "targetLines%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TargetLines.lex body | throwError "unsupported TargetLines token"
  let some p := TargetLines.parse ts | throwError "invalid TargetLines test syntax"
  return Lean.toExpr (ts,p)
