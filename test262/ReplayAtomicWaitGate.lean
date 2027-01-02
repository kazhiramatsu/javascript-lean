import ReplayBasis
import JModelAtomicWaitFile
import Test262AtomicWaitGate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicWaitGate%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicWaitGate.lex body | throwError "unsupported AtomicWaitGate token"
  let some p := AtomicWaitGate.parse ts | throwError "invalid AtomicWaitGate test syntax"
  return Lean.toExpr (ts,p)
