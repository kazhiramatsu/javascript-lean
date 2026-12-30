import ReplayBasis
import Test262SmTargetCall

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTargetCall%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTargetCall.lex body | throwError "unsupported SmTargetCall token"
  let some p := SmTargetCall.parse ts | throwError "invalid SmTargetCall test syntax"
  return Lean.toExpr (ts,p)
