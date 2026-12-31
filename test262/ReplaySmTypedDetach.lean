import ReplayBasis
import Test262SmTypedDetach

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTypedDetach%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTypedDetach.lex body | throwError "unsupported SmTypedDetach token"
  let some p := SmTypedDetach.parse ts | throwError "invalid SmTypedDetach test syntax"
  return Lean.toExpr (ts,p)
