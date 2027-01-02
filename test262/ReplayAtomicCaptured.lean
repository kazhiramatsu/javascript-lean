import ReplayBasis
import JModelAtomicCapturedFile
import Test262AtomicCaptured

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "atomicCaptured%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AtomicCaptured.lex body | throwError "unsupported AtomicCaptured token"
  let some p := AtomicCaptured.parse ts | throwError "invalid AtomicCaptured test syntax"
  return Lean.toExpr (ts,p)
