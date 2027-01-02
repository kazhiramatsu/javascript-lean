import ReplayBasis
import Test262CallerPolicy
import FlowCallerPolicyFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "callerPolicy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallerPolicy.lex body | throwError "unsupported CallerPolicy token"
  let some p := CallerPolicy.parse ts | throwError "invalid CallerPolicy test syntax"
  return Lean.toExpr (ts,p)
