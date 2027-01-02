import ReplayBasis
import Test262StringPair
import FlowClassStringPairFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "stringPair%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := StringPair.lex body | throwError "unsupported StringPair token"
  let some p := StringPair.parse ts | throwError "invalid StringPair test syntax"
  return Lean.toExpr (ts,p)
