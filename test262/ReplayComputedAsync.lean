import ReplayBasis
import FlowLinear
import JModelComputedLiteral
import Test262ComputedAsync
import Test262CallableKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "computedAsync%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ComputedAsync.lex body | throwError "unsupported ComputedAsync token"
  let some p := ComputedAsync.parse ts | throwError "invalid ComputedAsync test syntax"
  return Lean.toExpr (ts,p)
