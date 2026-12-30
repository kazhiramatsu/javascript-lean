import ReplayBasis
import Test262SmPromiseReaction

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smPromiseReaction%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmPromiseReaction.lex body | throwError "unsupported SmPromiseReaction token"
  let some p := SmPromiseReaction.parse ts | throwError "invalid SmPromiseReaction test syntax"
  return Lean.toExpr (ts,p)
