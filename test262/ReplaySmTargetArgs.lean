import ReplayBasis
import Test262SmTargetArgs

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTargetArgs%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTargetArgs.lex body | throwError "unsupported SmTargetArgs token"
  let some p := SmTargetArgs.parse ts | throwError "invalid SmTargetArgs test syntax"
  return Lean.toExpr (ts,p)
