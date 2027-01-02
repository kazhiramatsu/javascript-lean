import ReplayBasis
import Test262ErrorPrototype
import FlowErrorPrototypeFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "errorPrototype%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErrorPrototype.lex body | throwError "unsupported ErrorPrototype token"
  let some p := ErrorPrototype.parse ts | throwError "invalid ErrorPrototype test syntax"
  return Lean.toExpr (ts,p)
