import ReplayBasis
import Test262SmPromiseMeta

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "smPromiseMeta%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SmPromiseMeta.lex body | throwError "unsupported SmPromiseMeta token"
  let some p := SmPromiseMeta.parse ts | throwError "invalid SmPromiseMeta test syntax"
  return Lean.toExpr (ts,p)
