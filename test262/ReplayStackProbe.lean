import ReplayBasis
import Test262StackProbe

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stackProbe%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StackProbe.lex body | throwError "unsupported StackProbe token"
  let some p := StackProbe.parse ts | throwError "invalid StackProbe test syntax"
  return Lean.toExpr (ts,p)
