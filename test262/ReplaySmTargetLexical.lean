import ReplayBasis
import Test262SmTargetLexical

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smTargetLexical%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmTargetLexical.lex body | throwError "unsupported SmTargetLexical token"
  let some p := SmTargetLexical.parse ts | throwError "invalid SmTargetLexical test syntax"
  return Lean.toExpr (ts,p)
