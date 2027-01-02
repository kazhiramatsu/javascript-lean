import ReplayBasis
import JModelAsyncWaitOrigin
import Test262AtomicNotify

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicNotify%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicNotify.lex body | throwError "unsupported AtomicNotify token"
  let some p := AtomicNotify.parse ts | throwError "invalid AtomicNotify test syntax"
  return Lean.toExpr (ts,p)
