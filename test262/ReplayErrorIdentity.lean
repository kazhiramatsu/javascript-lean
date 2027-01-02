import ReplayBasis
import Test262ErrorIdentity
import FlowErrorBrandFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "errorIdentity%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErrorIdentity.lex body | throwError "unsupported ErrorIdentity token"
  let some p := ErrorIdentity.parse ts | throwError "invalid ErrorIdentity test syntax"
  return Lean.toExpr (ts,p)
