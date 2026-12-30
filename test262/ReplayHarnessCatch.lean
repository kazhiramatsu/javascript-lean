import ReplayBasis
import Test262HarnessCatch

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "harnessCatch%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := HarnessCatch.lex body | throwError "unsupported HarnessCatch token"
  let some p := HarnessCatch.parse ts | throwError "invalid HarnessCatch test syntax"
  return Lean.toExpr (ts,p)
