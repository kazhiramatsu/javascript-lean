import ReplayBasis
import Test262AsyncTargetUnary

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "asyncTargetUnary%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncTargetUnary.lex body | throwError "unsupported AsyncTargetUnary token"
  let some p := AsyncTargetUnary.parse ts | throwError "invalid AsyncTargetUnary test syntax"
  return Lean.toExpr (ts,p)
