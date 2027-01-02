import ReplayBasis
import JModelAtomicLockFile
import Test262AtomicLockFree

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicLockFree%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicLockFree.lex body | throwError "unsupported AtomicLockFree token"
  let some p := AtomicLockFree.parse ts | throwError "invalid AtomicLockFree test syntax"
  return Lean.toExpr (ts,p)
