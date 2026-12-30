import ReplayBasis
import Test262DecoratorGroups

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "decoratorGroups%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := DecoratorGroups.lex body | throwError "unsupported DecoratorGroups token"
  let some p := DecoratorGroups.parse ts | throwError "invalid DecoratorGroups test syntax"
  return Lean.toExpr (ts,p)
