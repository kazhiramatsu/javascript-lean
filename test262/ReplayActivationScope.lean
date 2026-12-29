import ReplayBasis
import Test262ActivationScope

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "activationScope%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ActivationScope.lex body | throwError "unsupported ActivationScope token"
  let some p := ActivationScope.parse ts | throwError "invalid ActivationScope test syntax"
  return Lean.toExpr (ts,p)
