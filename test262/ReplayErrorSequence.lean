import ReplayBasis
import Test262ErrorSequence
import FlowErrorSequenceFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "errorSequence%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ErrorSequence.lex body | throwError "unsupported ErrorSequence token"
  let some p := ErrorSequence.parse ts | throwError "invalid ErrorSequence test syntax"
  return Lean.toExpr (ts,p)
