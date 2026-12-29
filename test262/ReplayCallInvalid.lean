import ReplayBasis
import Test262CallInvalid

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "callInvalid%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallInvalid.lex body | throwError "unsupported CallInvalid token"
  let some p := CallInvalid.parse ts | throwError "invalid CallInvalid test syntax"
  return Lean.toExpr (ts,p)
