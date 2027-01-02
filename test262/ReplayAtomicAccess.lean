import ReplayBasis
import JModelAtomicFile
import Test262AtomicAccess

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicAccess%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicAccess.lex body | throwError "unsupported AtomicAccess token"
  let some p := AtomicAccess.parse ts | throwError "invalid AtomicAccess test syntax"
  return Lean.toExpr (ts,p)
