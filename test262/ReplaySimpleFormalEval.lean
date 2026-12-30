import ReplayBasis
import Test262SimpleFormalEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "simpleFormalEval%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SimpleFormalEval.lex body | throwError "unsupported SimpleFormalEval token"
  let some p := SimpleFormalEval.parse ts | throwError "invalid SimpleFormalEval test syntax"
  return Lean.toExpr (ts,p)
