import ReplayBasis
import JModelAsyncWaitDirect
import Test262AtomicImmediate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicImmediate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicImmediate.lex body | throwError "unsupported AtomicImmediate token"
  let some p := AtomicImmediate.parse ts | throwError "invalid AtomicImmediate test syntax"
  return Lean.toExpr (ts,p)
