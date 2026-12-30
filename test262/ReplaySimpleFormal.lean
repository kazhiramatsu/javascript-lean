import ReplayBasis
import Test262SimpleFormal

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "simpleFormal%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SimpleFormal.lex body | throwError "unsupported SimpleFormal token"
  let some p := SimpleFormal.parse ts | throwError "invalid SimpleFormal test syntax"
  return Lean.toExpr (ts,p)
